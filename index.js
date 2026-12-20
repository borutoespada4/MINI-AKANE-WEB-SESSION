// runner-server.js — AKANE MD VF (français) + VE (anglais) : le "backend" réel, à déployer sur Téo Héberg
// (ou tout hébergement qui garde un process Node vivant en continu, avec disque
// persistant). C'est ICI que tournent les bots pour de vrai, 24/7. Le site sur Render
// (webpair.js) n'est qu'une façade qui relaie ses requêtes vers cette API.
import express from 'express'
import fs from 'fs'
import crypto from 'crypto'
import os from 'os'
import path from 'path'
import { spawn } from 'child_process'
import { REPO_CONFIG, repoReady, prepareRepos } from './repoManager.js'
import { CONFIG } from './config.js'

const VERSIONS = ['vf', 've']
const parseVersion = (v) => (VERSIONS.includes(v) ? v : 'vf')

// ── À REMPLIR UNE FOIS : valeurs lues par les bots vf et ve (process.env) ──
process.env.BANCHECK_API_KEY = CONFIG.BANCHECK_API_KEY
process.env.SITE_URL = CONFIG.SITE_URL
const PORT = CONFIG.PORT
process.env.RUNNER_PORT = String(PORT) // les bots s'en servent pour retrouver le pseudo d'un numéro (localhost uniquement)

const app = express()
app.use(express.json())
app.set('trust proxy', true) // derrière le proxy Render : req.ip = vraie IP du visiteur

// ── Sécurité : seule webpair.js (le front sur Render) doit pouvoir appeler cette API.
// Sans ça, n'importe qui trouvant l'URL du runner pourrait faire tourner des bots à ta
// place. Définis la MÊME valeur pour RUNNER_KEY sur Téo Héberg et sur Render.
const RUNNER_KEY = CONFIG.RUNNER_KEY
if (!RUNNER_KEY) {
    console.error('❌ RUNNER_KEY manquante dans config.js')
    process.exit(1)
}
function requireRunnerKey(req, res, next) {
    if (req.get('x-runner-key') !== RUNNER_KEY) return res.status(401).json({ error: 'Clé runner invalide' })
    next()
}

// ── Capacité du serveur ──
// MAX_BOTS : nombre maximal de bots (vf + ve) connectés en même temps.
// Chaque bot est un process Node séparé (~100-150 MiB) : sur 3,91 GiB, ~20 bots est une limite sûre.
// Modifiable sans toucher au code : variable d'env MAX_BOTS sur Téo Héberg.
const MAX_BOTS = CONFIG.MAX_BOTS
// Au-delà de ce pourcentage de mémoire, les NOUVELLES connexions sont refusées (les bots déjà en ligne ne sont pas touchés)
const MEM_REFUSE_PCT = CONFIG.MEM_REFUSE_PCT
// Limite mémoire du plan Téo Héberg, utilisée seulement si le conteneur ne l'indique pas (env MEMORY_LIMIT_MB pour forcer)
const DEFAULT_MEMORY_LIMIT_MB = 4004
// Un bot qui n'envoie plus son signal 💓 (process figé) depuis ce délai est tué puis relancé automatiquement
const HEARTBEAT_TIMEOUT_MS = 6 * 60 * 1000

const pendingCodes  = new Map() // "version:number" -> { status, code, error }
const activeBots    = new Map() // "version:number" -> { child, version, connected, restartCount }
const intentionalStops = new WeakSet()
const SESSIONS_FILE = './sessions/pair_sessions.json'
const INSTANCES_DIR = './instances' // config + session par numéro (léger, pas de copie de code)

// ── Registre PERSISTANT (sur le disque du runner) : total d'utilisateurs + parrainage.
// Indépendant de l'état de connexion : un parrain déconnecté garde tous ses filleuls.
// Règle : un filleul n'est crédité que quand SON bot s'est connecté au moins une fois,
// et seulement s'il est nouveau (jamais connecté avant) et parrainé par un autre numéro.
const REFERRAL_GOAL = 20
const DATA_DIR = './data'
const REGISTRY_FILE = './data/registry.json'
const pendingRefs = new Map()  // "version:number" -> pseudo du parrain pour ce pairing en cours
const pendingUsers = new Map() // "version:number" -> pseudo de la personne qui se connecte

function loadRegistry() {
    try {
        const r = JSON.parse(fs.readFileSync(REGISTRY_FILE, 'utf-8'))
        return { totalUsers: r.totalUsers || [], referrers: r.referrers || {}, referredBy: r.referredBy || {}, usernames: r.usernames || {} }
    } catch (e) {
        return { totalUsers: [], referrers: {}, referredBy: {}, usernames: {} }
    }
}
function saveRegistry() {
    try {
        fs.mkdirSync(DATA_DIR, { recursive: true })
        fs.writeFileSync(REGISTRY_FILE + '.tmp', JSON.stringify(registry, null, 2))
        fs.renameSync(REGISTRY_FILE + '.tmp', REGISTRY_FILE)
    } catch (e) { console.error('❌ Sauvegarde du registre impossible :', e.message) }
}
const registry = loadRegistry()

const USERNAME_RE = /^[a-z0-9_]{3,20}$/
const sha = (t) => crypto.createHash('sha256').update(String(t)).digest('hex')

// Réserve un pseudo. Il appartient au navigateur qui possède le jeton secret (token).
function claimUsername(name, token) {
    if (!USERNAME_RE.test(name)) return { error: 'Pseudo invalide : 3 à 20 caractères (lettres, chiffres ou _)' }
    if (typeof token !== 'string' || token.length < 16) return { error: 'Jeton invalide' }
    const existing = registry.usernames[name]
    if (existing) {
        if (existing.tokenHash === sha(token)) return { ok: true, username: name }
        return { error: 'Ce pseudo est déjà pris, choisis-en un autre' }
    }
    registry.usernames[name] = { tokenHash: sha(token), number: null, createdAt: Date.now() }
    saveRegistry()
    return { ok: true, username: name }
}

function ownsUsername(name, token) {
    const u = registry.usernames[name]
    return !!(u && typeof token === 'string' && u.tokenHash === sha(token))
}

// Accepte un pseudo, ou (anciens liens) un numéro déjà lié à un pseudo. Sinon : pas de parrain.
function resolveRef(ref) {
    const r = String(ref || '').toLowerCase().replace(/[^a-z0-9_]/g, '')
    if (registry.usernames[r]) return r
    const found = Object.keys(registry.usernames).find(n => registry.usernames[n].number === r)
    return found || null
}

function recordConnection(number, ref, ownName) {
    // Le pseudo est rattaché au numéro à sa première connexion
    let changed = false
    if (ownName && registry.usernames[ownName] && !registry.usernames[ownName].number) {
        registry.usernames[ownName].number = number
        changed = true
    }
    if (registry.totalUsers.includes(number)) { if (changed) saveRegistry(); return false } // déjà connecté avant : pas un nouveau filleul
    registry.totalUsers.push(number)
    let credited = false
    const parrain = ref ? registry.usernames[ref] : null
    if (parrain && ref !== ownName && parrain.number !== number && !registry.referredBy[number]) {
        registry.referredBy[number] = ref
        if (!registry.referrers[ref]) registry.referrers[ref] = []
        registry.referrers[ref].push(number)
        credited = true
        console.log(`🎁 Filleul crédité : +${number} -> parrain ${ref} (${registry.referrers[ref].length}/${REFERRAL_GOAL})`)
    }
    saveRegistry()
    return credited
}

function referralInfo(name) {
    const count = (registry.referrers[name] || []).length
    return { code: name, count, goal: REFERRAL_GOAL, remaining: Math.max(0, REFERRAL_GOAL - count), unlocked: count >= REFERRAL_GOAL }
}

// Classement : seuls les pseudos enregistrés apparaissent (jamais un numéro de téléphone)
function leaderboard(limit = 10) {
    return Object.entries(registry.referrers)
        .filter(([name, list]) => registry.usernames[name] && list.length > 0)
        .map(([name, list]) => ({ username: name, count: list.length, since: registry.usernames[name].createdAt || 0 }))
        .sort((a, b) => b.count - a.count || a.since - b.since)
        .slice(0, limit)
        .map(({ username, count }) => ({ username, count }))
}

// Les numéros déjà restaurés depuis les sessions existantes ont forcément été connectés une fois
function backfillTotalUsers() {
    try {
        if (!fs.existsSync(SESSIONS_FILE)) return
        const list = JSON.parse(fs.readFileSync(SESSIONS_FILE, 'utf-8'))
        let added = 0
        for (const entry of list) {
            const number = typeof entry === 'string' ? entry : entry.number
            if (number && !registry.totalUsers.includes(number)) { registry.totalUsers.push(number); added++ }
        }
        if (added) saveRegistry()
    } catch (e) {}
}

// Un même numéro peut avoir un process vf ET un process ve en parallèle : la clé DOIT inclure la version,
// sinon spawnBot() pense que c'est "le même bot" et tue le process de l'autre version silencieusement.
function botKey(number, version) { return `${version}:${number}` }

function saveSession(number, version) {
    try {
        if (!fs.existsSync('./sessions')) fs.mkdirSync('./sessions', { recursive: true })
        let list = fs.existsSync(SESSIONS_FILE) ? JSON.parse(fs.readFileSync(SESSIONS_FILE, 'utf-8')) : []
        list = list.map(entry => typeof entry === 'string' ? { number: entry, version: 'vf' } : entry)
        const existing = list.find(entry => entry.number === number)
        if (existing) existing.version = version || existing.version || 'vf'
        else list.push({ number, version: version || 'vf' })
        fs.writeFileSync(SESSIONS_FILE, JSON.stringify(list, null, 2))
    } catch (e) {}
}

function removeSession(number) {
    try {
        if (!fs.existsSync(SESSIONS_FILE)) return
        let list = JSON.parse(fs.readFileSync(SESSIONS_FILE, 'utf-8'))
        list = list.map(entry => typeof entry === 'string' ? { number: entry, version: 'vf' } : entry)
        list = list.filter(entry => entry.number !== number)
        fs.writeFileSync(SESSIONS_FILE, JSON.stringify(list, null, 2))
    } catch (e) {}
}

// Bots réellement en ligne à cet instant (et non « déjà connecté un jour »)
function getConnectedCount() {
    let count = 0
    for (const bot of activeBots.values()) if (bot.online) count++
    return count
}

// ── Mémoire du serveur (celle du conteneur, comme sur le panneau Téo Héberg) ──
function readText(f) { try { return fs.readFileSync(f, 'utf-8') } catch (e) { return null } }
function readNum(f) { const t = readText(f); if (t == null) return null; const n = Number(t.trim()); return Number.isFinite(n) ? n : null }
function statField(file, key) {
    const t = readText(file)
    const m = t && t.match(new RegExp('^' + key + ' (\\d+)', 'm'))
    return m ? Number(m[1]) : 0
}
function rssKb(pid) {
    const t = readText(`/proc/${pid}/status`)
    const m = t && t.match(/VmRSS:\s+(\d+) kB/)
    return m ? Number(m[1]) : 0
}

function getMemory() {
    const MB = 1024 * 1024
    let limit = Number(CONFIG.MEMORY_LIMIT_MB) * MB || null
    let used = null

    // cgroup v2 puis v1 (le cache disque est retiré, comme le fait le panneau)
    const cur2 = readNum('/sys/fs/cgroup/memory.current')
    if (cur2 != null) {
        used = cur2 - statField('/sys/fs/cgroup/memory.stat', 'inactive_file')
        const max2 = readNum('/sys/fs/cgroup/memory.max')
        if (!limit && max2) limit = max2
    } else {
        const cur1 = readNum('/sys/fs/cgroup/memory/memory.usage_in_bytes')
        if (cur1 != null) {
            used = cur1 - statField('/sys/fs/cgroup/memory/memory.stat', 'total_inactive_file')
            const max1 = readNum('/sys/fs/cgroup/memory/memory.limit_in_bytes')
            if (!limit && max1) limit = max1
        }
    }

    // Pas de cgroup lisible : on additionne la mémoire des process du runner
    if (used == null) {
        let kb = rssKb(process.pid)
        for (const b of activeBots.values()) if (b.child && b.child.pid) kb += rssKb(b.child.pid)
        used = kb * 1024
    }

    if (!limit) limit = DEFAULT_MEMORY_LIMIT_MB * MB
    if (limit > os.totalmem()) limit = os.totalmem()
    used = Math.max(0, used)

    return {
        percent: Math.min(100, Math.round((used / limit) * 1000) / 10),
        usedMb: Math.round(used / MB),
        limitMb: Math.round(limit / MB)
    }
}

// Renvoie un message d'erreur si le serveur ne peut pas accueillir un NOUVEAU bot, sinon null
async function capacityError(key) {
    if (activeBots.has(key)) return null // reconnexion d'un bot déjà présent : pas de place supplémentaire
    const mem = getMemory()
    if (mem.percent >= MEM_REFUSE_PCT) return `Serveur presque plein (mémoire à ${mem.percent} %). Réessaie dans quelques minutes.`
    const total = activeBots.size
    if (total >= MAX_BOTS) return `Serveur complet : ${MAX_BOTS} bots maximum en même temps. Réessaie plus tard.`
    return null
}

function instanceDirFor(version, number) { return path.join(INSTANCES_DIR, version, number) }

// ── Thèmes : themes.json = { "Nom": "lien de la photo" }. Le premier est le thème par défaut.
// Relu à chaque appel : un thème ajouté apparaît sur le site sans redémarrer le runner.
function loadThemes() {
    try {
        return Object.entries(JSON.parse(fs.readFileSync('./themes.json', 'utf-8')))
            .filter(([, url]) => typeof url === 'string' && /^https?:\/\//.test(url.trim()))
            .map(([name, url]) => ({ key: name, label: name, image: url.trim() }))
    } catch (e) {
        console.error('❌ themes.json illisible :', e.message)
        return []
    }
}
// Thème choisi sur le site ; s'il n'existe plus, on prend le premier de la liste
function findTheme(name) {
    const list = loadThemes()
    return list.find(t => t.key === name) || list[0]
}

// ── Mode "script" : le bot se connecte ici UNE fois, envoie à l'utilisateur un deploy.js sur son WhatsApp
// (avec sa session dedans), puis on l'arrête : il tournera chez l'utilisateur, sur son propre panel.
// Lien de téléchargement du code du bot : sans état, signé avec RUNNER_KEY, valable 7 jours.
const DL_DAYS = 7
function dlSig(version, exp) { return crypto.createHmac('sha256', RUNNER_KEY).update(`${version}.${exp}`).digest('hex').slice(0, 32) }
function dlToken(version) { const exp = Date.now() + DL_DAYS * 86400000; return `${exp}.${dlSig(version, exp)}` }
function dlTokenOk(version, token) {
    const [exp, sig] = String(token || '').split('.')
    if (!/^\d+$/.test(exp || '') || Number(exp) < Date.now() || !sig) return false
    const good = Buffer.from(dlSig(version, exp)), got = Buffer.from(sig)
    return good.length === got.length && crypto.timingSafeEqual(good, got)
}
// Archive du repo du bot (sans node_modules, .git, sessions, database), recréée au plus toutes les 5 min
const tarJobs = new Map()
function buildBotArchive(version) {
    const dir = REPO_CONFIG[version]?.dir
    if (!dir || !repoReady[version]) return Promise.reject(new Error('repo pas prêt'))
    const out = path.resolve(DATA_DIR, `bot-${version}.tar.gz`)
    try { if (Date.now() - fs.statSync(out).mtimeMs < 5 * 60 * 1000) return Promise.resolve(out) } catch (e) {}
    if (tarJobs.has(version)) return tarJobs.get(version)
    fs.mkdirSync(DATA_DIR, { recursive: true })
    const tmp = out + '.tmp'
    const job = new Promise((resolve, reject) => {
        const p = spawn('tar', ['-czf', tmp, '--exclude=./node_modules', '--exclude=./.git', '--exclude=./database', '--exclude=./sessions', '-C', path.resolve(dir), '.'])
        p.on('error', reject)
        p.on('close', code => {
            if (code !== 0) return reject(new Error('tar a échoué'))
            fs.renameSync(tmp, out); resolve(out)
        })
    }).finally(() => tarJobs.delete(version))
    tarJobs.set(version, job)
    return job
}
// Le bot a envoyé le script : on le coupe SANS le déconnecter de WhatsApp et on efface sa session ici
// (la même session ne doit jamais tourner à deux endroits)
function finishExport(key, number, version) {
    const entry = activeBots.get(key)
    if (!entry || entry.exported) return
    entry.exported = true
    clearTimeout(entry.exportTimer)
    intentionalStops.add(entry.child)
    try { entry.child.kill('SIGKILL') } catch (e) {}
    activeBots.delete(key)
    removeSession(number)
    try { fs.rmSync(path.join(instanceDirFor(version, number), 'sessions'), { recursive: true, force: true }) } catch (e) {}
    delete siteSecrets[number]; saveSiteSecrets()
    pendingCodes.set(key, { status: 'exported', code: null, error: null })
    console.log(`📦 Script envoyé à +${number} (${version}), bot arrêté ici`)
}

// Lance le process du bot pour CE numéro, isolé de tous les autres (config + session séparées, code + node_modules partagés)
function spawnBot(number, version, isRestore) {
    const key = botKey(number, version)
    const existing = activeBots.get(key)
    if (existing) {
        if (existing.connected && !isRestore) return existing
        try { existing.child.kill('SIGTERM') } catch (e) {}
        activeBots.delete(key)
    }

    const repoDir = REPO_CONFIG[version]?.dir
    if (!repoDir || !repoReady[version]) throw new Error(`Le bot ${version} est encore en préparation sur le serveur, réessaie dans quelques instants`)

    const instDir = instanceDirFor(version, number)
    fs.mkdirSync(path.join(instDir, 'database'), { recursive: true })
    fs.mkdirSync(path.join(instDir, 'sessions'), { recursive: true })

    // Une demande manuelle depuis le site (isRestore=false) doit TOUJOURS repartir d'une session
    // WhatsApp vierge : sinon, si d'anciens identifiants encore valides traînent (test précédent,
    // reconnexion jamais nettoyée...), le bot se reconnecte silencieusement avec eux, sans jamais
    // générer de nouveau code — l'utilisateur voit "connecté" sans avoir rien entré sur son tel.
    // Une restauration serveur (isRestore=true) doit au contraire garder la session existante.
    if (!isRestore) {
        try { fs.rmSync(path.join(instDir, 'sessions'), { recursive: true, force: true }) } catch (e) {}
        fs.mkdirSync(path.join(instDir, 'sessions'), { recursive: true })
        // Nouvelle connexion demandée depuis le site : le message de confirmation doit être renvoyé
        try { fs.rmSync(path.join(instDir, `welcome_${number}.flag`), { force: true }) } catch (e) {}
    }

    let cfg = {}
    try { cfg = JSON.parse(fs.readFileSync(path.join(instDir, 'settings.json'), 'utf-8')) } catch (e) {}

    const theme = findTheme(cfg.theme)
    const exportMode = cfg.mode === 'script'
    const dlBase = String(CONFIG.DOWNLOAD_BASE || CONFIG.SITE_URL || '').replace(/\/+$/, '')

    const child = spawn('node', ['index.js'], {
        cwd: repoDir,
        env: { ...process.env, INSTANCE_DIR: path.resolve(instDir), OWNER_NUMBER: number, REFERRAL_GOAL: String(REFERRAL_GOAL), BOT_LANG: version === 've' ? 'en' : 'fr', BOT_PREFIX: String(cfg.prefix || ''), BOT_THEME: theme?.key || '', BOT_THEME_IMAGE: theme?.image || '', BOT_EXPORT: exportMode ? '1' : '', BOT_PUBLIC: cfg.access === 'public' ? '1' : '', BOT_TUTO_URL: String(CONFIG.LINKS?.tuto || ''), BOT_EXPORT_URL: exportMode ? `${dlBase}/bot/${version}.tar.gz?t=${dlToken(version)}` : '' },
        stdio: ['ignore', 'pipe', 'pipe']
    })

    const entry = { child, version, connected: false, online: false, restartCount: 0, lastBeat: Date.now(), beats: 0 }
    activeBots.set(key, entry)
    if (!isRestore) pendingCodes.set(key, { status: 'pending', code: null, error: null })

    child.stdout.on('data', d => {
        let text = d.toString()
        // Signal de vie 💓 (envoyé chaque minute par index.js) : sert de détecteur de process figé, pas affiché
        if (text.includes('💓')) {
            entry.lastBeat = Date.now()
            entry.beats++
            text = text.split('\n').filter(l => !l.includes('💓')).join('\n')
            if (!text.trim()) return
        }
        process.stdout.write(`[bot:${number}:${version}] ${text}`)
        if (text.includes('🔌 Connexion fermée')) entry.online = false
        if (exportMode && text.includes('📦 EXPORT_DONE')) finishExport(key, number, version)

        const codeMatch = text.match(/[🔐🔑]\s*CODE\s*:\s*([A-Za-z0-9-]+)/)
        if (codeMatch && !entry.connected) {
            pendingCodes.set(key, { status: 'ready', code: codeMatch[1], error: null })
        }
        if (/✅[^\n]*connect/i.test(text)) {
            entry.connected = true
            entry.online = true
            if (exportMode) {
                pendingCodes.set(key, { status: 'exporting', code: null, error: null })
                if (!entry.exportTimer) entry.exportTimer = setTimeout(() => {
                    if (entry.exported) return
                    entry.failed = true
                    intentionalStops.add(entry.child)
                    try { entry.child.kill('SIGKILL') } catch (e) {}
                    activeBots.delete(key)
                    pendingCodes.set(key, { status: 'error', code: null, error: 'Impossible de préparer ton script. Réessaie.' })
                }, 4 * 60 * 1000)
            } else {
                pendingCodes.set(key, { status: 'connected', code: null, error: null })
                saveSession(number, version)
            }
            recordConnection(number, pendingRefs.get(key), pendingUsers.get(key))
            pendingRefs.delete(key)
            pendingUsers.delete(key)
        }
    })
    child.stderr.on('data', d => process.stderr.write(`[bot:${number}:${version}:err] ${d}`))

    child.on('error', e => {
        console.error(`❌ Impossible de lancer +${number} (${version}) :`, e.message)
        if (activeBots.get(key) === entry) activeBots.delete(key)
        pendingCodes.set(key, { status: 'error', code: null, error: `Lancement impossible : ${e.message}` })
    })

    child.on('exit', code => {
        console.log(`⚠️ Bot +${number} (${version}) arrêté (code ${code})`)
        if (activeBots.get(key) === entry) activeBots.delete(key)
        entry.online = false
        if (entry.exported || entry.failed) return
        if (intentionalStops.has(child)) {
            pendingCodes.set(key, { status: 'idle', code: null, error: null })
            return
        }

        // Appareil délié depuis WhatsApp : index.js supprime la session puis quitte → inutile de relancer
        const hasCreds = fs.existsSync(path.join(instDir, 'sessions', 'main', 'creds.json'))
        if ((entry.connected || isRestore) && !hasCreds) {
            console.log(`🚪 +${number} (${version}) s'est déconnecté de WhatsApp — session retirée`)
            removeSession(number)
            pendingCodes.set(key, { status: 'error', code: null, error: 'Déconnecté de WhatsApp (appareil délié)' })
            return
        }

        if (entry.connected || isRestore) {
            // Un bot connecté (ou restauré) doit rester disponible 24/7 : on garde sa session
            // et on le relance automatiquement après un arrêt inattendu.
            pendingCodes.set(key, { status: 'restarting', code: null, error: 'Redémarrage automatique du bot...' })
            const delay = Math.min(5000 * Math.max(1, entry.restartCount + 1), 60000)
            console.log(`🔁 Relance automatique de +${number} (${version}) dans ${Math.round(delay / 1000)}s`)
            setTimeout(() => {
                try {
                    const restored = spawnBot(number, version, true)
                    restored.restartCount = entry.restartCount + 1
                    console.log(`✅ Bot +${number} (${version}) relancé, session conservée`)
                } catch (e) {
                    console.error(`❌ Relance impossible pour +${number} (${version}):`, e.message)
                    pendingCodes.set(key, { status: 'error', code: null, error: `Relance impossible : ${e.message}` })
                }
            }, delay)
        } else {
            pendingCodes.set(key, { status: 'error', code: null, error: `Le bot s'est arrêté au démarrage (code ${code}). Regarde les logs serveur.` })
        }
    })

    return entry
}

async function restoreSessions() {
    if (!fs.existsSync(SESSIONS_FILE)) return
    let list = []
    try { list = JSON.parse(fs.readFileSync(SESSIONS_FILE, 'utf-8')) } catch (e) { return }
    list = list.map(entry => typeof entry === 'string' ? { number: entry, version: 'vf' } : entry)
    for (const { number, version } of list) {
        const v = parseVersion(version)
        const instDir = instanceDirFor(v, number)
        if (!fs.existsSync(path.join(instDir, 'sessions'))) { removeSession(number); continue }
        try { spawnBot(number, v, true) } catch (e) { console.error(`Erreur restauration +${number}:`, e.message) }
        await new Promise(r => setTimeout(r, 1500))
    }
}

// ── Routes API (appelées par webpair.js sur Render, jamais directement par le navigateur) ──

app.post('/pair', requireRunnerKey, async function(req, res) {
    const number = req.body.number
    const version = parseVersion(req.body.version)
    if (!number || number.replace(/[^0-9]/g, '').length < 7) return res.json({ error: 'Numero invalide' })
    const clean = number.replace(/[^0-9]/g, '')
    const full = await capacityError(botKey(clean, version))
    if (full) return res.json({ error: full })
    const own = String(req.body.username || '').toLowerCase().replace(/[^a-z0-9_]/g, '')
    if (own && ownsUsername(own, req.body.token)) pendingUsers.set(botKey(clean, version), own)
    const ref = resolveRef(req.body.ref)
    if (ref && ref !== own) pendingRefs.set(botKey(clean, version), ref)

    try {
        spawnBot(clean, version, false)
        res.json({ ok: true, number: clean })
    } catch (e) {
        pendingCodes.set(botKey(clean, version), { status: 'error', code: null, error: e.message })
        res.json({ error: e.message })
    }
})

app.post('/disconnect', requireRunnerKey, async function(req, res) {
    const number = (req.body.number || '').replace(/[^0-9]/g, '')
    const version = parseVersion(req.body.version)
    if (!number) return res.json({ error: 'Numero invalide' })

    const key = botKey(number, version)
    const entry = activeBots.get(key)
    if (!entry) return res.json({ ok: true, note: 'Aucun process actif pour ce numéro/version côté serveur' })
    intentionalStops.add(entry.child)
    try { entry.child.kill('SIGKILL') } catch (e) {}
    activeBots.delete(key)
    removeSession(number)
    pendingCodes.set(key, { status: 'error', code: null, error: 'Déconnecté manuellement' })
    res.json({ ok: true })
})

app.get('/code/:number', requireRunnerKey, async function(req, res) {
    const clean = req.params.number.replace(/[^0-9]/g, '')
    const version = parseVersion(req.query.version)

    const entry = pendingCodes.get(botKey(clean, version))
    if (!entry) return res.json({ status: 'not_found' })
    res.json(entry)
})

app.get('/stats', requireRunnerKey, async function(req, res) {
    res.json({ connected: getConnectedCount(), totalUsers: registry.totalUsers.length, totalReferred: Object.keys(registry.referredBy).length, maxBots: MAX_BOTS, memory: getMemory() })
})

app.post('/username/claim', requireRunnerKey, function(req, res) {
    const name = String(req.body.username || '').toLowerCase()
    res.json(claimUsername(name, req.body.token))
})

app.get('/referrals/:code', requireRunnerKey, function(req, res) {
    const name = req.params.code.toLowerCase().replace(/[^a-z0-9_]/g, '')
    if (!registry.usernames[name]) return res.json({ error: 'Pseudo introuvable' })
    res.json(referralInfo(name))
})

app.get('/leaderboard', requireRunnerKey, function(req, res) {
    res.json({ leaderboard: leaderboard(10) })
})

// Appelé par les bots eux-mêmes (message de bienvenue) : localhost uniquement, sans clé.
app.get('/internal/user/:number', function(req, res) {
    const ip = req.socket.remoteAddress
    if (!['127.0.0.1', '::1', '::ffff:127.0.0.1'].includes(ip)) return res.status(403).json({ error: 'interdit' })
    const number = req.params.number.replace(/[^0-9]/g, '')
    const username = Object.keys(registry.usernames).find(n => registry.usernames[n].number === number) || null
    res.json({ username })
})

// ══════════════════════════════════════════════════════════════════════
// SITE : la page web (dossier ./public) + ses routes /api/*, sur le même port que le runner.
// Le navigateur n'a donc pas besoin de la clé RUNNER_KEY.
// ══════════════════════════════════════════════════════════════════════
const SECRETS_FILE = './data/secrets.json'
const SUGGESTIONS_FILE = './data/suggestions.json'
let siteSecrets = {} // number -> { hash, tokenHash, version }
try { siteSecrets = JSON.parse(fs.readFileSync(SECRETS_FILE, 'utf-8')) } catch (e) {}
function saveSiteSecrets() {
    try {
        fs.mkdirSync(DATA_DIR, { recursive: true })
        fs.writeFileSync(SECRETS_FILE + '.tmp', JSON.stringify(siteSecrets, null, 2))
        fs.renameSync(SECRETS_FILE + '.tmp', SECRETS_FILE)
    } catch (e) { console.error('❌ Sauvegarde des secrets du site impossible :', e.message) }
}
const digits = (n) => String(n || '').replace(/\D/g, '')
const validToken = (t) => typeof t === 'string' && t.length >= 16 && t.length <= 200
const versionForLang = (lang) => (lang === 'en' ? 've' : 'vf')
function ownsNumber(number, secret) {
    const e = siteSecrets[number]
    return !!(e && typeof secret === 'string' && secret.length >= 16 && e.hash === sha(secret))
}
function isOnline(number) { return VERSIONS.some(v => activeBots.get(botKey(number, v))?.connected) }
function stopBot(number, version) {
    const key = botKey(number, version)
    const entry = activeBots.get(key)
    if (entry) {
        intentionalStops.add(entry.child)
        try { entry.child.kill('SIGKILL') } catch (e) {}
        activeBots.delete(key)
    }
    removeSession(number)
    pendingCodes.set(key, { status: 'error', code: null, error: 'Déconnecté manuellement' })
}

// Anti-spam : 8 demandes de connexion par IP et par 10 minutes
const pairHits = new Map()
function pairLimited(ip) {
    const now = Date.now()
    const arr = (pairHits.get(ip) || []).filter(t => now - t < 10 * 60 * 1000)
    if (arr.length >= 8) { pairHits.set(ip, arr); return true }
    arr.push(now); pairHits.set(ip, arr)
    return false
}

app.get('/api/themes', (req, res) => res.json({ themes: loadThemes() }))

app.get('/api/stats', (req, res) => {
    let sessions = 0
    try { sessions = JSON.parse(fs.readFileSync(SESSIONS_FILE, 'utf-8')).length } catch (e) {}
    const online = getConnectedCount()
    res.json({ connected: online, disconnected: Math.max(0, sessions - online), totalUsers: registry.totalUsers.length, ...CONFIG.LINKS })
})

app.post('/api/account', (req, res) => {
    if (!validToken(req.body.token)) return res.json({ list: [] })
    const th = sha(req.body.token)
    const list = Object.keys(siteSecrets).filter(n => siteSecrets[n].tokenHash === th && VERSIONS.some(v => activeBots.has(botKey(n, v))))
    res.json({ list })
})

app.post('/api/pair', async (req, res) => {
    const { prefix, lang, theme, token, secret } = req.body
    const mode = req.body.mode === 'script' ? 'script' : 'host'
    const access = req.body.access === 'public' ? 'public' : 'private'
    const number = digits(req.body.number)
    if (number.length < 8 || number.length > 15) return res.json({ error: 'Numéro invalide (format international, sans + ni espaces)' })
    if (typeof prefix !== 'string' || !prefix || prefix.length > 3 || /\s/.test(prefix)) return res.json({ error: 'Le préfixe doit faire 1 à 3 caractères, sans espace.' })
    if (!validToken(token)) return res.json({ error: 'Session du navigateur invalide, recharge la page.' })
    if (pairLimited(req.ip)) return res.json({ error: 'Trop de demandes, réessaie dans quelques minutes.' })
    if (siteSecrets[number] && isOnline(number) && !ownsNumber(number, secret)) {
        return res.json({ error: 'Ce numéro est déjà connecté depuis un autre navigateur.' })
    }
    const version = versionForLang(lang)
    const full = await capacityError(botKey(number, version))
    if (full) return res.json({ error: full })

    const other = VERSIONS.find(v => v !== version)
    if (activeBots.has(botKey(number, other))) stopBot(number, other)

    try {
        const instDir = instanceDirFor(version, number)
        fs.mkdirSync(instDir, { recursive: true })
        fs.writeFileSync(path.join(instDir, 'settings.json'), JSON.stringify({ prefix, lang: lang === 'en' ? 'en' : 'fr', theme: String(theme || '').slice(0, 60), mode, access }))
        spawnBot(number, version, false)
    } catch (e) {
        pendingCodes.set(botKey(number, version), { status: 'error', code: null, error: e.message })
        return res.json({ error: e.message })
    }
    const newSecret = crypto.randomBytes(24).toString('hex')
    siteSecrets[number] = { hash: sha(newSecret), tokenHash: sha(token), version }
    saveSiteSecrets()
    res.json({ ok: true, number, secret: newSecret })
})

app.get('/api/code/:number', (req, res) => {
    const number = digits(req.params.number)
    const version = siteSecrets[number]?.version || 'vf'
    const key = botKey(number, version)
    const entry = pendingCodes.get(key)
    if (entry && entry.status !== 'idle') {
        if (entry.status === 'connected' || entry.status === 'ready' || entry.status === 'pending' || entry.status === 'restarting' || entry.status === 'exporting' || entry.status === 'exported' || entry.status === 'error') {
            return res.json(entry.status === 'ready' ? { ...entry, method: 'code' } : entry)
        }
    }
    if (activeBots.get(key)?.connected) return res.json({ status: 'connected' }) // bot restauré après un redémarrage du runner
    res.json({ status: 'not_found' })
})

app.post('/api/restart', (req, res) => {
    const number = digits(req.body.number)
    if (!ownsNumber(number, req.body.secret)) return res.json({ error: 'Session introuvable. Déconnecte puis reconnecte ton numéro.' })
    const version = siteSecrets[number].version || 'vf'
    const key = botKey(number, version)
    const entry = activeBots.get(key)
    if (!entry) return res.json({ error: 'Session introuvable. Déconnecte puis reconnecte ton numéro.' })
    pendingCodes.set(key, { status: 'restarting', code: null, error: 'Redémarrage du bot…' })
    try { entry.child.kill('SIGTERM') } catch (e) {} // le gestionnaire 'exit' relance le bot en gardant sa session
    res.json({ ok: true })
})

app.post('/api/disconnect', (req, res) => {
    const number = digits(req.body.number)
    if (!ownsNumber(number, req.body.secret)) return res.json({ error: 'Action non autorisée pour ce numéro.' })
    stopBot(number, siteSecrets[number].version || 'vf')
    delete siteSecrets[number]
    saveSiteSecrets()
    res.json({ ok: true })
})

app.post('/api/theme-suggestions', (req, res) => {
    const name = String(req.body.name || '').trim().slice(0, 60)
    const source = String(req.body.source || '').trim().slice(0, 60)
    if (name.length < 2 || source.length < 2) return res.json({ error: 'Indique le nom du perso et le film ou l’anime.' })
    if (!validToken(req.body.token)) return res.json({ error: 'Session du navigateur invalide, recharge la page.' })
    try {
        let list = []
        try { list = JSON.parse(fs.readFileSync(SUGGESTIONS_FILE, 'utf-8')) } catch (e) {}
        list.push({ name, source, at: Date.now() })
        fs.mkdirSync(DATA_DIR, { recursive: true })
        fs.writeFileSync(SUGGESTIONS_FILE, JSON.stringify(list.slice(-500), null, 2))
        res.json({ ok: true })
    } catch (e) { res.json({ error: 'Envoi impossible. Réessaie.' }) }
})

// Téléchargement du code du bot par le deploy.js (lien signé, voir dlToken)
app.get('/bot/:file', async (req, res) => {
    const m = /^(vf|ve)\.tar\.gz$/.exec(req.params.file)
    if (!m || !dlTokenOk(m[1], req.query.t)) return res.status(403).send('forbidden')
    try { res.download(await buildBotArchive(m[1]), req.params.file) }
    catch (e) { console.error('❌ archive du bot :', e.message); res.status(503).send('bot pas prêt, réessaie dans une minute') }
})

app.use(express.static('./public'))

// Pas de clé requise sur /health et /ping : c'est ce que le panneau Téo Héberg (ou toi)
// utilise pour vérifier que le runner est vivant, sans passer par Render.
app.get('/ping',  function(req, res) { res.send('pong') })
app.get('/health',function(req, res) {
    res.set('Cache-Control', 'no-store')
    res.json({ status: 'ok', uptime: process.uptime(), connected: getConnectedCount(), bots: activeBots.size, maxBots: MAX_BOTS, memory: getMemory(), repos: repoReady })
})

setInterval(function() {
    const mem = getMemory()
    console.log(`keep-alive | RAM ${mem.percent}% (${mem.usedMb}/${mem.limitMb} MiB) | bots ${activeBots.size}/${MAX_BOTS} (${getConnectedCount()} en ligne)`)
}, 4 * 60 * 1000)

// Détecteur de bots figés : un bot dont le process ne donne plus signe de vie est tué,
// puis relancé automatiquement (session conservée) par le gestionnaire 'exit' de spawnBot().
setInterval(function() {
    const now = Date.now()
    for (const [key, entry] of activeBots) {
        if (entry.beats > 0 && now - entry.lastBeat > HEARTBEAT_TIMEOUT_MS) {
            console.log(`🧟 ${key} ne répond plus (aucun signal depuis ${Math.round((now - entry.lastBeat) / 60000)} min) — redémarrage forcé`)
            entry.lastBeat = now
            try { entry.child.kill('SIGKILL') } catch (e) {}
        }
    }
}, 60 * 1000)

// Une erreur isolée ne doit jamais faire tomber le runner (et donc tous les bots avec lui)
process.on('unhandledRejection', err => console.error('⚠️ unhandledRejection :', err && err.message || err))
process.on('uncaughtException',  err => console.error('⚠️ uncaughtException :',  err && err.message || err))

const server = app.listen(PORT, function() {
    console.log('AKANE MD Runner -> http://localhost:' + PORT)
    backfillTotalUsers()
    prepareRepos()
    restoreSessions().catch(e => console.error('Erreur restoreSessions:', e.message))
})

server.on('error', (err) => {
    if (err.code === 'EADDRINUSE') {
        console.error(`❌ Le port ${PORT} est déjà utilisé par un autre process — le runner ne peut pas démarrer. Redémarre complètement le service.`)
    } else {
        console.error('❌ Erreur du serveur runner :', err.message)
    }
    process.exit(1)
})
