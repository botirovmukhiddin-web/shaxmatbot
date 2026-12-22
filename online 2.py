# -*- coding: utf-8 -*-
"""
Mini App'ning onlayn qismi: baza, onlayn holat, takliflar, raqib topish,
jonli o'yinlar, soat, reyting va profil. Qo'shimcha kutubxona kerak emas.

Hamma o'zgarish bitta qulf (LOCK) ichida bajariladi, shuning uchun bitta
o'yinchi hech qachon ikkita o'yinga tushib qolmaydi. Bot bitta jarayonda
(instance) ishlashi kerak: Render'da ham bittadan oshirmang.

Baza: TURSO_DATABASE_URL va TURSO_AUTH_TOKEN berilsa Turso (doimiy),
bo'lmasa DB_PATH'dagi (yoki yonidagi data.db) oddiy SQLite fayli.
"""
import base64
import json
import os
import random
import secrets
import sqlite3
import sys
import threading
import time
import traceback
import urllib.request

import economy as eco

B = None  # bot.py moduli (start() da beriladi)
LOCK = threading.RLock()
BOOT = secrets.token_hex(4)  # server har yonganda yangi

HOLD = 10          # so'rov yangilik kutib turadigan vaqt
TTL = 18           # shuncha vaqt so'rov kelmasa, o'yinchi oflayn
OFF_LOSE = 60      # soatli o'yinda shuncha oflayn tursa, yutqazadi
WAIT_JOIN = {"r": 25, "f": 180}  # ikkala o'yinchi ulanishini kutish
FIRST_MOVE = 45    # soatli o'yinda birinchi yurish uchun
SLOW_LIMIT = 3 * 86400           # soatsiz o'yinda bitta yurish uchun
INV_DIRECT, INV_OFFLINE, INV_LINK = 60, 600, 900
INV_COOLDOWN, INV_PER_MIN = 30, 6
TCS = {"3+2": (180, 2), "5+0": (300, 0), "10+0": (600, 0), "15+10": (900, 10), "0": None}

USERS, MATCHES, INVITES, QUEUE = {}, {}, {}, {}
COUNT = [0, 0]  # onlayn, bo'sh
READY = False
DURABLE = bool(os.environ.get("TURSO_DATABASE_URL") or os.environ.get("DB_PATH"))
AWAY, SEEK_LIMIT = "away", 300  # qidiruv 5 daqiqadan keyin to'xtaydi


# ====================================================================
# BAZA
# ====================================================================
SCHEMA = [
    "CREATE TABLE IF NOT EXISTS users(id INTEGER PRIMARY KEY, name TEXT, username TEXT, photo TEXT, created INTEGER,"
    " c_r INTEGER DEFAULT 1200, c_n INTEGER DEFAULT 0, c_w INTEGER DEFAULT 0, c_l INTEGER DEFAULT 0, c_d INTEGER DEFAULT 0,"
    " s_r INTEGER DEFAULT 1200, s_n INTEGER DEFAULT 0, s_w INTEGER DEFAULT 0, s_l INTEGER DEFAULT 0, s_d INTEGER DEFAULT 0)",
    "CREATE TABLE IF NOT EXISTS games(id TEXT PRIMARY KEY, g TEXT, kind TEXT, tc TEXT, wid INTEGER, bid INTEGER, mv TEXT,"
    " st TEXT, ver INTEGER, res TEXT, why TEXT, wd INTEGER, bd INTEGER, started INTEGER, ended INTEGER)",
    "CREATE TABLE IF NOT EXISTS friends(a INTEGER, b INTEGER, PRIMARY KEY(a, b))",
    "CREATE INDEX IF NOT EXISTS games_w ON games(wid, ended)",
    "CREATE INDEX IF NOT EXISTS games_b ON games(bid, ended)",
    "CREATE INDEX IF NOT EXISTS games_live ON games(ended)",
    "CREATE INDEX IF NOT EXISTS users_c ON users(c_r)",
    "CREATE INDEX IF NOT EXISTS users_s ON users(s_r)",
]
# Har bir versiya bazaga bir marta, bitta tranzaksiyada qo'llanadi (schema_v jadvali)
MIGRATIONS = [SCHEMA, eco.MIGRATION]


def migrate():
    DB.run([("CREATE TABLE IF NOT EXISTS schema_v(v INTEGER PRIMARY KEY)", ())])
    done = {r[0] for r in DB.run([("SELECT v FROM schema_v", ())])[0]}
    for v, sql in enumerate(MIGRATIONS, 1):
        if v not in done:
            DB.run([(q, ()) for q in sql] + [("INSERT INTO schema_v(v) VALUES(?)", (v,))])


class SqlError(Exception):
    pass


class FileDb:
    def __init__(self, path):
        self.lock = threading.Lock()
        self.con = sqlite3.connect(path, check_same_thread=False, isolation_level=None)
        self.con.execute("PRAGMA journal_mode=WAL")

    def run(self, stmts):
        with self.lock:
            try:
                self.con.execute("BEGIN")
                out = [self.con.execute(q, a).fetchall() for q, a in stmts]
                self.con.execute("COMMIT")
                return out
            except sqlite3.Error as e:
                if self.con.in_transaction:
                    self.con.execute("ROLLBACK")
                raise SqlError(str(e))


class TursoDb:
    """Turso'ning HTTP API'si. Bir nechta buyruq shartli batch bilan ketadi: bittasi xato bo'lsa, hammasi bekor."""

    def __init__(self, url, token):
        self.url = "https://" + url.split("://", 1)[-1].rstrip("/") + "/v2/pipeline"
        if url.startswith("http://"):  # faqat mahalliy sinov uchun
            self.url = url.rstrip("/") + "/v2/pipeline"
        self.token = token

    @staticmethod
    def _enc(v):
        if v is None:
            return {"type": "null"}
        if isinstance(v, int):
            return {"type": "integer", "value": str(int(v))}
        if isinstance(v, float):
            return {"type": "float", "value": v}
        return {"type": "text", "value": str(v)}

    @staticmethod
    def _dec(c):
        t = c.get("type")
        return None if t == "null" else int(c["value"]) if t == "integer" else c.get("value")

    def run(self, stmts):
        qs = [("BEGIN", ())] + list(stmts) + [("COMMIT", ())]
        steps = [{"stmt": {"sql": q, "args": [self._enc(x) for x in a]}} for q, a in qs]
        for i in range(1, len(steps)):
            steps[i]["condition"] = {"type": "ok", "step": i - 1}
        steps.append({"stmt": {"sql": "ROLLBACK", "args": []},
                      "condition": {"type": "not", "cond": {"type": "ok", "step": len(qs) - 1}}})
        body = {"requests": [{"type": "batch", "batch": {"steps": steps}}, {"type": "close"}]}
        req = urllib.request.Request(self.url, json.dumps(body).encode(), {
            "Content-Type": "application/json", "Authorization": "Bearer " + self.token})
        with urllib.request.urlopen(req, timeout=15) as r:
            res = json.load(r)["results"][0]
        if res.get("type") != "ok":
            raise SqlError(str((res.get("error") or {}).get("message")))
        res = res["response"]["result"]
        err = next((e for e in res["step_errors"][:len(qs)] if e), None)
        if err or not res["step_results"][len(qs) - 1]:
            raise SqlError(str((err or {}).get("message")))
        return [[tuple(self._dec(c) for c in row) for row in x["rows"]] for x in res["step_results"][1:len(qs) - 1]]


DB = None
_dirty, _dirty_ev, _write_lock = {}, threading.Event(), threading.Lock()


def save(key, sql, args):
    """LOCK ichida chaqiriladi. Bir paytdagi yozuvlar bitta tranzaksiyada ketadi."""
    _dirty[key] = (sql, args)
    _dirty_ev.set()


def _write():
    with _write_lock:
        with LOCK:
            batch = dict(_dirty)
            _dirty.clear()
            _dirty_ev.clear()
        if not batch:
            return True
        try:
            DB.run(list(batch.values()))
            return True
        except Exception as e:
            print("Baza yozuvi xato:", type(e).__name__, e, flush=True)
            with LOCK:  # yangiroq qiymatni eskisi bilan almashtirmaymiz
                for k, v in batch.items():
                    _dirty.setdefault(k, v)
            return False


def _writer():
    wait = 1
    while True:
        _dirty_ev.wait()
        if _write():
            wait = 1
        else:
            time.sleep(wait)
            wait = min(wait * 2, 30)
            _dirty_ev.set()


def flush():
    for _ in range(3):
        if _write():
            return


# ====================================================================
# O'YINCHILAR VA ONLAYN HOLAT
# ====================================================================
class User:
    def __init__(self, uid):
        self.id, self.name, self.username, self.photo = uid, "O'yinchi", "", ""
        self.st = {g: {"r": 1200, "n": 0, "w": 0, "l": 0, "d": 0} for g in "cs"}
        self.created = int(time.time())
        self.seen, self.v, self.polls = 0, 1, 0
        self.cond = threading.Condition(LOCK)
        self.ai = self.idle = False
        self.eco = eco.new_eco()
        self.mid = None      # hozirgi (yoki natijasi hali yopilmagan) o'yin
        self.queue = None    # (o'yin, vaqt)
        self.ev = []         # [(raqam, matn)]
        self.evn = 0
        self.sent, self.cool = [], {}
        self.msg = None      # botdan yuborilgan oxirgi xabar

    def online(self):
        return time.time() - self.seen < TTL

    def match(self):
        m = MATCHES.get(self.mid)
        return m if m and m.phase != "over" else None

    def bump(self):
        self.v += 1
        self.cond.notify_all()

    def tell(self, text):
        self.evn += 1
        self.ev = (self.ev + [(self.evn, text)])[-5:]
        self.bump()

    def save(self):
        a = [self.id, self.name, self.username, self.photo, self.created]
        for g in "cs":
            a += [self.st[g][k] for k in "rnwld"]
        a.append(json.dumps(self.eco, separators=(",", ":")))
        save(("u", self.id), "INSERT OR REPLACE INTO users(id,name,username,photo,created,c_r,c_n,c_w,c_l,c_d,"
             "s_r,s_n,s_w,s_l,s_d,eco) VALUES(%s)" % ",".join("?" * 16), a)

    def card(self, g=None):
        d = {"id": self.id, "name": self.name, "photo": self.photo, "status": status(self)}
        d["r"] = self.st[g]["r"] if g else {x: self.st[x]["r"] for x in "cs"}
        d["dnd"] = bool(self.eco["dnd"])
        return dict(d, **eco.deco(self.eco))


USER_COLS = "id,name,username,photo,created,c_r,c_n,c_w,c_l,c_d,s_r,s_n,s_w,s_l,s_d,eco"


def _row_user(r):
    u = User(r[0])
    u.name, u.username, u.photo, u.created = r[1] or "O'yinchi", r[2] or "", r[3] or "", r[4]
    for i, g in enumerate("cs"):
        u.st[g] = dict(zip("rnwld", r[5 + 5 * i:10 + 5 * i]))
    u.eco = eco.read_eco(r[15])
    return u


def load(uid, create=False):
    """LOCK'siz chaqiriladi, chunki bazaga murojaat qilishi mumkin."""
    u = USERS.get(uid)
    if u:
        return u
    rows = DB.run([("SELECT %s FROM users WHERE id=?" % USER_COLS, (uid,))])[0]
    if not rows and not create:
        return None
    with LOCK:
        return USERS.setdefault(uid, _row_user(rows[0]) if rows else User(uid))


def status(u):
    """on (bo'sh), away (ilova ochiq, lekin tegmayapti), game, pending, off."""
    if u.match():
        return "game"
    if not u.online():
        return "off"
    if u.ai:
        return "game"
    if u.queue or outgoing(u) or incoming(u):
        return "pending"
    return AWAY if u.idle else "on"


STATUS_ERR = {"game": "%s hozir o'yinda.", "pending": "%s hozir boshqa taklif bilan band."}


# ====================================================================
# TAKLIFLAR
# ====================================================================
def outgoing(u):
    return next((i for i in INVITES.values() if i["host"] == u.id), None)


def incoming(u):
    return next((i for i in INVITES.values() if i["to"] == u.id), None)


def drop_invite(i, host_text="", to_text=""):
    if INVITES.pop(i["id"], None):
        h, t = USERS.get(i["host"]), USERS.get(i["to"])
        if h and t:  # shu odamga darrov qayta-qayta taklif yuborib bo'lmaydi
            h.cool[t.id] = time.time() + INV_COOLDOWN
        if h:
            h.tell(host_text) if host_text else h.bump()
        if t:
            t.tell(to_text) if to_text else t.bump()


def clear_pending(u):
    """O'yin boshlanganda yoki qidiruvga kirganda eski takliflar va navbat bekor bo'ladi."""
    u.queue = None
    QUEUE.pop(u.id, None)
    for i in [i for i in INVITES.values() if u.id in (i["host"], i["to"])]:
        if i["host"] == u.id:
            drop_invite(i, to_text="Taklif bekor qilindi")
        else:
            drop_invite(i, host_text="%s hozir band" % u.name)


def new_invite(u, g, tc, col, to=None, rematch=False):
    now = time.time()
    if u.match():
        return "Avval hozirgi o'yinni tugat."
    u.sent = [t for t in u.sent if now - t < 60]
    if len(u.sent) >= INV_PER_MIN:
        return "Juda ko'p taklif yubording. Bir daqiqa kut."
    if to:
        if to.id == u.id:
            return "O'zingni taklif qilolmaysan."
        if to.eco["dnd"] and not rematch:
            return "%s hozir takliflarni qabul qilmayapti." % to.name
        s = status(to)
        if s in STATUS_ERR:
            return STATUS_ERR[s] % to.name
        if incoming(to):
            return STATUS_ERR["pending"] % to.name
        left = u.cool.get(to.id, 0) - now
        if left > 0:
            return "%s ga qayta taklif uchun %d soniya kut." % (to.name, left + 1)
    clear_pending(u)
    life = INV_LINK if not to else INV_DIRECT if to.online() else INV_OFFLINE
    i = {"id": secrets.token_hex(6), "host": u.id, "to": to.id if to else None, "g": g, "tc": tc, "col": col,
         "exp": now + life}
    INVITES[i["id"]] = i
    u.sent.append(now)
    u.cool = {k: v for k, v in u.cool.items() if v > now}
    if to:
        to.bump()
        if not to.online():
            notify(to, "👥 <b>%s</b> seni %s o'ynashga chaqiryapti!" % (B.esc(u.name), NAME[g]), "i" + i["id"])
    u.bump()
    return i


def inv_view(i, u):
    h = USERS[i["host"]]
    t = USERS.get(i["to"])
    return {"id": i["id"], "g": i["g"], "tc": i["tc"], "col": i["col"], "left": max(0, int(i["exp"] - time.time())),
            "from": h.card(i["g"]), "to": t.card(i["g"]) if t else None,
            "link": B.app_link("i" + i["id"]) if h is u and not t else None}


def my_ref(uid):
    return "u%d_%s" % (uid, B.mac("ref", str(uid), 12))


def ref_user(ref):
    try:
        uid, sig = ref[1:].split("_")
        if ref[0] == "u" and B.hmac.compare_digest(sig.encode(), B.mac("ref", uid, 12).encode()):
            return load(int(uid), True)
    except (ValueError, IndexError):
        pass
    return None


def ref_text(ref):
    """Bot chatida havola bosilganda ko'rinadigan matn."""
    if not READY:
        return "👥 Seni o'yinga chaqirishyapti!"
    if ref[:1] == "i":
        with LOCK:
            i = INVITES.get(ref[1:])
            return i and "👥 <b>%s</b> seni %s o'ynashga chaqiryapti!" % (B.esc(USERS[i["host"]].name), NAME[i["g"]])
    u = ref_user(ref)
    return u and "👥 <b>%s</b> seni o'yinga chaqiryapti!" % B.esc(u.name)


NAME = {"c": "shaxmat", "s": "shashka"}


def befriend(a, b):
    for x, y in ((a.id, b.id), (b.id, a.id)):
        save(("f", x, y), "INSERT OR IGNORE INTO friends(a,b) VALUES(?,?)", (x, y))


# ====================================================================
# O'YIN (JONLI)
# ====================================================================
def other(c):
    return "b" if c == "w" else "w"


class Match:
    def __init__(self, mid, g, kind, tc, p, names):
        self.id, self.g, self.kind, self.tc, self.p, self.names = mid, g, kind, tc, p, names
        self.t = TCS[tc]
        self.game = B.new_game(g, "o", rl=120)
        self.mv, self.ver, self.phase = "", 1, "wait"
        base = self.t[0] if self.t else 0
        self.clk = {"w": float(base), "b": float(base)}
        self.at = self.moved = time.time()   # navbat boshlangan vaqt / oxirgi yurish
        self.made = time.time()
        self.started = int(self.made)
        self.over = self.draw = None
        self.no_draw = {"w": -1, "b": -1}    # shu yurishda durang allaqachon taklif qilingan
        self.joined, self.resumed = set(), False
        self.delta = {}
        self.on = {"w": True, "b": True}
        self._snap = (0, "")

    def turn(self):
        return "w" if self.game["w"] else "b"

    def col(self, uid):
        return "w" if self.p["w"] == uid else "b"

    def user(self, c):
        return USERS[self.p[c]]

    def left(self, c):
        v = self.clk[c]
        if self.phase == "play" and c == self.turn():
            v -= time.time() - self.at
        return max(0.0, v)

    def early(self):
        """Hali ikkala tomon ham yurmagan: natijasiz bekor qilsa bo'ladi."""
        return self.game["n"] < 2

    def changed(self):
        self.ver += 1
        self.save()
        for c in "wb":
            self.user(c).bump()

    def state(self):
        return [self.id, self.g, self.kind, self.tc, self.p, self.names, self.mv, self.ver,
                {c: round(self.left(c), 1) for c in "wb"}, self.draw, self.no_draw, int(self.moved), self.started]

    def snap(self):
        """Imzolangan nusxa: baza o'chib ketsa ham o'yin o'yinchining telefonidan tiklanadi."""
        if self._snap[0] != self.ver:
            d = B.pack(self.state())
            self._snap = (self.ver, d + "." + B.mac("snap2", d))
        return self._snap[1]

    def save(self):
        o = self.over
        save(("g", self.id), "INSERT OR REPLACE INTO games(id,g,kind,tc,wid,bid,mv,st,ver,res,why,wd,bd,started,ended)"
             " VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
             (self.id, self.g, self.kind, self.tc, self.p["w"], self.p["b"], self.mv,
              "" if o else json.dumps(self.state(), ensure_ascii=False), self.ver, o[0] if o else None,
              o[1] if o else None, self.delta.get("w"), self.delta.get("b"), self.started,
              int(time.time()) if o else None))

    def view(self, uid):
        me, op = self.col(uid), other(self.col(uid))
        pl = {}
        for c in "wb":
            u = self.user(c)
            pl[c] = dict(eco.deco(u.eco), id=u.id, name=u.name, photo=u.photo, r=u.st[self.g]["r"])
        d = {"id": self.id, "g": self.g, "kind": self.kind, "tc": self.tc, "mv": self.mv, "ver": self.ver,
             "phase": self.phase, "over": self.over, "draw": self.draw, "you": me, "turn": self.turn(), "p": pl,
             "clk": {c: int(self.left(c) * 1000) for c in "wb"} if self.t else None,
             "run": self.phase == "play", "on": self.user(op).online(), "early": self.early(),
             "nodraw": self.no_draw[me] == self.game["n"], "delta": self.delta, "joined": self.p[op] in self.joined}
        if self.phase == "play":
            d["snap"] = self.snap()
            if self.t and not d["on"]:
                d["off"] = max(0, int(OFF_LOSE - (time.time() - self.user(op).seen - TTL)))
        return d

    # ------------------------------------------------------------------
    def play(self):
        self.phase, self.at = "play", time.time()
        self.moved = self.moved if self.resumed else self.at
        self.changed()

    def join(self, uid):
        if self.phase == "wait":
            new = uid not in self.joined
            self.joined.add(uid)
            if len(self.joined) == 2 and all(self.user(c).online() for c in "wb"):
                self.play()
            elif new:
                for c in "wb":
                    self.user(c).bump()

    def flagged(self):
        """Vaqt tugadi. Raqibda faqat shoh qolgan bo'lsa durang."""
        c = self.turn()
        self.clk[c] = 0.0
        self.at = time.time()
        if self.g == "c" and all(x in ".Kk" or x.isupper() == (c == "w") for x in self.game["b"]):
            return self.finish("d", "vaqt tugadi, raqibda dona yetmaydi")
        self.finish(other(c), "vaqt tugadi")

    def move(self, uid, code, n):
        c = self.col(uid)
        if self.phase != "play" or self.turn() != c or n != len(self.mv) // 3 or not isinstance(code, str) \
                or len(code) != 3:
            return
        if self.t and self.left(c) <= 0:
            return self.flagged()
        now = time.time()
        try:
            B.room_apply(self.game, code)
        except (ValueError, IndexError):
            return
        self.mv += code
        if self.t:
            self.clk[c] -= now - self.at
            if self.turn() != c:
                self.clk[c] += self.t[1]
        self.at = self.moved = now
        self.resumed = False
        if self.draw == other(c):
            self.draw = None
        o = self.game.get("over")
        if o:
            return self.finish(*o)
        self.changed()
        if self.turn() != c and not self.t:
            self.ping(other(c), "♟ <b>%s</b> yurdi. Sening navbating!" % B.esc(self.user(c).name))

    def ping(self, c, text):
        if not self.user(c).online():
            notify(self.user(c), text)

    def finish(self, res, why):
        """res: w, b, d yoki x (natijasiz)."""
        if self.over:
            return
        for c in "wb":
            self.clk[c] = self.left(c)
        self.phase, self.over, self.draw = "over", [res, why], None
        if res != "x":
            us = {c: self.user(c) for c in "wb"}
            if self.kind == "r":
                r = {c: us[c].st[self.g]["r"] for c in "wb"}
                exp = 1 / (1 + 10 ** ((r["b"] - r["w"]) / 400))
                got = {"w": 1, "b": 0, "d": .5}[res]
                for c, e, x in (("w", exp, got), ("b", 1 - exp, 1 - got)):
                    s = us[c].st[self.g]
                    new = max(100, round(s["r"] + (40 if s["n"] < 15 else 24) * (x - e)))
                    self.delta[c] = new - s["r"]
                    s["r"] = new
                    s["n"] += 1
            for c in "wb":
                us[c].st[self.g]["d" if res == "d" else "w" if res == c else "l"] += 1
            eco.played(self, res)
            for c in "wb":
                us[c].save()
            _top.clear()
        self.changed()
        self.made = time.time()
        for c in "wb":
            if res != "x" or self.kind == "f":
                self.ping(c, "🏁 <b>%s</b> bilan o'yin tugadi. Natijani ko'r." % B.esc(self.user(other(c)).name))

    def tick(self, now):
        if self.phase == "over":
            if now - self.made > 900:
                MATCHES.pop(self.id, None)
            return
        if self.phase == "wait":
            if now - self.made < WAIT_JOIN["f" if self.resumed else self.kind]:
                return
            if self.resumed and self.joined:
                return self.play()
            keep = [self.user(c) for c in "wb" if self.p[c] in self.joined and self.user(c).online()]
            self.finish("x", "raqib ulanmadi" if len(keep) == 1 else "o'yin boshlanmadi")
            if self.kind == "r" and not self.resumed:  # kelgan o'yinchi qidiruvni davom ettiradi
                for u in keep:
                    u.mid = None
                    enqueue(u, self.g, self.tc)
            return
        for c in "wb":  # raqibning ulanishi o'zgarsa, darhol bildiramiz
            on = self.user(c).online()
            if on != self.on[c]:
                self.on[c] = on
                self.user(other(c)).bump()
        if not self.t:
            if now - self.moved > SLOW_LIMIT:
                self.finish("x", "uzoq vaqt yurilmadi") if self.early() else \
                    self.finish(other(self.turn()), "3 kun ichida yurilmadi")
            return
        if self.left(self.turn()) <= 0:
            return self.flagged()
        if self.early() and now - self.at > FIRST_MOVE:
            return self.finish("x", "birinchi yurish qilinmadi")
        gone = sorted((self.user(c).seen, c) for c in "wb" if now - self.user(c).seen > TTL + OFF_LOSE)
        if gone:
            self.finish("x", "raqib chiqib ketdi") if self.early() else \
                self.finish(other(gone[0][1]), "raqib chiqib ketdi")


def new_match(g, kind, tc, w, b):
    clear_pending(w)
    clear_pending(b)
    m = Match(secrets.token_hex(6), g, kind, tc, {"w": w.id, "b": b.id}, {"w": w.name, "b": b.name})
    MATCHES[m.id] = m
    w.mid = b.mid = m.id
    if kind == "f":
        befriend(w, b)
    m.changed()
    return m


def restore(s):
    """Bazadagi yoki telefondagi nusxadan o'yinni tiklaydi. LOCK ichida."""
    mid, g, kind, tc, p, names, mv, ver, clk, draw, no_draw, moved, started = s
    old = MATCHES.get(mid)
    if old and (old.phase == "over" or old.ver >= ver):
        return
    for c in "wb":
        u = USERS[p[c]]
        if u.match() and u.mid != mid:
            return
    m = Match(mid, g, kind, tc, p, names)
    for i in range(0, len(mv), 3):
        B.room_apply(m.game, mv[i:i + 3])
    m.mv, m.ver, m.clk, m.draw, m.no_draw = mv, ver, clk, draw, no_draw
    m.moved, m.started, m.resumed = moved, started, True
    MATCHES[mid] = m
    for c in "wb":
        u = USERS[p[c]]
        clear_pending(u)
        u.mid = mid
        if u.name == "O'yinchi":
            u.name = names[c]
        if old and p[c] in old.joined:
            m.joined.add(p[c])
    if not m.t:
        m.phase = "play"
    m.save()  # versiya oshmaydi: raqib telefonida bitta yurish yangiroq nusxa bo'lishi mumkin
    for c in "wb":
        USERS[p[c]].bump()


def from_snap(u, snap):
    """LOCK'siz. Imzo to'g'ri va o'yin tugamagan bo'lsa tiklaydi."""
    try:
        d, sig = snap.split(".")
        if not B.hmac.compare_digest(sig.encode(), B.mac("snap2", d).encode()):
            return
        s = B.unpack(d)
        if u.id not in s[4].values():
            return
        cur = MATCHES.get(s[0])
        if cur and cur.ver >= s[7]:
            return
        row = DB.run([("SELECT ended FROM games WHERE id=?", (s[0],))])[0]
        if row and row[0][0]:
            return
        for x in s[4].values():
            load(x, True)
        with LOCK:
            restore(s)
    except (ValueError, AttributeError, IndexError, TypeError):
        return


# ====================================================================
# TASODIFIY RAQIB
# ====================================================================
def window(sec):
    """Reyting farqi: avval 150, kutgan sari har soniyada 20 ga kengayadi."""
    return 150 + 20 * sec


def pair_up(u):
    """Navbatdagi u uchun eng yaqin reytingli raqibni topadi. LOCK ichida."""
    g, tc, at = QUEUE[u.id]
    now, r = time.time(), u.st[g]["r"]
    pool = [USERS[x] for x, q in QUEUE.items() if q[0] == g and q[1] == tc and x != u.id
            and abs(USERS[x].st[g]["r"] - r) <= window(now - min(at, q[2]))]
    pool = [x for x in pool if x.online() and not x.match()]
    if not pool:
        return None
    pair = [u, min(pool, key=lambda x: (abs(x.st[g]["r"] - r), QUEUE[x.id][2]))]
    random.shuffle(pair)
    return new_match(g, "r", tc, *pair)


def enqueue(u, g, tc):
    """LOCK ichida: juftlash va navbatga qo'yish bitta bo'linmas amal."""
    clear_pending(u)
    QUEUE[u.id] = (g, tc, time.time())
    u.queue = QUEUE[u.id]
    if not pair_up(u):
        u.bump()


# ====================================================================
# BOT XABARLARI
# ====================================================================
def notify(u, text, ref=""):
    if not B.BASE:
        return

    def job():
        old, u.msg = u.msg, None
        if old:
            B.api("deleteMessage", chat_id=u.id, message_id=old)
        x = B.send(u.id, text, [[B.app_btn("🎮 Ilovani ochish", ref)]])
        if x.get("ok"):
            u.msg = x["result"]["message_id"]
    B.POOL.submit(job)


# ====================================================================
# SO'ROVLAR
# ====================================================================
def view(u):
    m = MATCHES.get(u.mid)
    out, inc, q = outgoing(u), incoming(u), u.queue
    return {"boot": BOOT, "v": u.v, "on": COUNT, "me": dict(eco.me(u), id=u.id, name=u.name, photo=u.photo, st=u.st, fr=eco.worn(u.eco, "frame")),
            "out": inv_view(out, u) if out else None, "inc": inv_view(inc, u) if inc else None,
            "queue": {"g": q[0], "tc": q[1], "sec": int(time.time() - q[2])} if q else None,
            "match": m.view(u.id) if m else None, "ev": u.ev, "ref": B.app_link(my_ref(u.id))}


def touch(u):
    back = not u.online()
    u.seen = time.time()
    m = u.match()
    if m and back:
        m.on[m.col(u.id)] = True
        m.user(other(m.col(u.id))).bump()


def a_sync(u, q):
    if q.get("snap"):
        from_snap(u, str(q["snap"]))
    with LOCK:
        touch(u)
        u.ai, u.idle = bool(q.get("ai")), bool(q.get("idle"))
        m = u.match()
        if m and q.get("mid") == m.id:
            m.join(u.id)
        if q.get("boot") == BOOT and q.get("v") == u.v and u.polls < 4:
            u.polls += 1
            try:
                end = time.time() + HOLD
                while q["v"] == u.v and time.time() < end:
                    u.cond.wait(end - time.time())
            finally:
                u.polls -= 1
        return view(u)


def a_bye(u, q):
    """Ilova yopildi yoki fonga o'tdi."""
    with LOCK:
        u.seen = 0
        u.ai = False
        if u.queue:
            u.queue = None
            QUEUE.pop(u.id, None)
        m = u.match()
        if m:
            u.seen = time.time() - TTL
            m.on[m.col(u.id)] = False
            m.user(other(m.col(u.id))).bump()
    return {"ok": 1}


def a_find(u, q):
    g, tc = q.get("g"), q.get("tc")
    if g not in NAME or not TCS.get(tc):
        return "Xato so'rov"
    if u.match():
        return "Avval hozirgi o'yinni tugat."
    if u.queue and u.queue[:2] == (g, tc):
        return None
    u.mid = None
    enqueue(u, g, tc)


def a_cancel(u, q):
    """Qidiruvni yoki o'zi yuborgan taklifni bekor qiladi."""
    if not u.match():
        clear_own(u)


def clear_own(u):
    u.queue = None
    QUEUE.pop(u.id, None)
    i = outgoing(u)
    if i:
        drop_invite(i, to_text="%s taklifni bekor qildi" % u.name)
    u.bump()


def a_invite(u, q, to=None):
    g, tc, col = q.get("g"), q.get("tc"), q.get("col")
    if g not in NAME or tc not in TCS or col not in ("w", "b", "r"):
        return "Xato so'rov"
    if q.get("to") and not to:
        return "Bu o'yinchi topilmadi."
    x = new_invite(u, g, tc, col, to)
    return x if isinstance(x, str) else None


def a_accept(u, q):
    i = INVITES.get(q.get("id"))
    if not i or i["exp"] < time.time():
        return "Taklifning muddati tugagan yoki u bekor qilingan."
    if i["to"] not in (None, u.id):
        return "Bu taklif boshqa o'yinchiga yuborilgan."
    if i["host"] == u.id:
        return "Bu sening o'z taklifing. Uni do'stingga yubor."
    h = USERS[i["host"]]
    if u.match():
        return "Avval hozirgi o'yinni tugat."
    if h.match():
        return STATUS_ERR["game"] % h.name
    INVITES.pop(i["id"])
    hc = i["col"] if i["col"] in ("w", "b") else random.choice("wb")
    h.cool.pop(u.id, None)
    new_match(i["g"], "f", i["tc"], *((h, u) if hc == "w" else (u, h)))
    if not h.online():
        notify(h, "✅ <b>%s</b> taklifingni qabul qildi! 3 daqiqa ichida ilovani och." % B.esc(u.name))


def a_decline(u, q):
    i = INVITES.get(q.get("id"))
    if i and i["to"] == u.id:
        drop_invite(i, host_text="%s taklifni rad etdi" % u.name)
    elif i and i["to"] is None and i["host"] != u.id:  # havola boshqalar uchun ochiq qoladi
        USERS[i["host"]].tell("%s taklifni rad etdi" % u.name)


def a_open(u, q):
    """Havola orqali kirgan o'yinchiga kim chaqirganini ko'rsatadi."""
    ref = str(q.get("ref"))
    if ref[:1] == "i":
        with LOCK:
            i = INVITES.get(ref[1:])
            if not i or (i["to"] not in (None, u.id)):
                return {"err": "Taklifning muddati tugagan yoki u bekor qilingan. Do'stingdan yangisini so'ra."}
            if i["host"] == u.id:
                return {"own": 1}
            befriend(u, USERS[i["host"]])
            return {"inv": inv_view(i, u)}
    h = ref_user(ref)
    if not h:
        return {"err": "Bu havola noto'g'ri. Do'stingdan yangisini so'ra."}
    if h.id == u.id:
        return {"own": 1}
    with LOCK:
        befriend(u, h)
        i = outgoing(h)
        if i and i["to"] in (None, u.id):
            return {"inv": inv_view(i, u)}
        return {"host": h.card()}


def with_match(f):
    def run(u, q):
        m = u.match()
        if m and m.id == q.get("id"):
            f(u, q, m, m.col(u.id))
    return run


@with_match
def a_move(u, q, m, c):
    m.move(u.id, q.get("mv"), q.get("n"))


@with_match
def a_resign(u, q, m, c):
    if m.early():
        m.finish("x", "o'yin bekor qilindi")
    else:
        m.finish(other(c), "taslim bo'lindi")


@with_match
def a_draw(u, q, m, c):
    if m.phase == "play" and not m.draw and m.no_draw[c] != m.game["n"] and not m.early():
        m.draw = c
        m.no_draw[c] = m.game["n"]
        m.changed()
        m.ping(other(c), "🤝 <b>%s</b> durang taklif qilyapti" % B.esc(u.name))


@with_match
def a_drawok(u, q, m, c):
    if m.phase == "play" and m.draw == other(c):
        m.finish("d", "kelishuv bo'yicha")


@with_match
def a_drawno(u, q, m, c):
    if m.draw == other(c):
        m.draw = None
        m.user(other(c)).tell("Raqib durangni rad etdi")
        m.changed()


def a_leave(u, q):
    m = MATCHES.get(u.mid)
    if m and m.phase == "over":
        u.mid = None
        u.bump()


def a_rematch(u, q):
    m = MATCHES.get(u.mid)
    if not m or m.phase != "over":
        return "O'yin topilmadi."
    c = m.col(u.id)
    opp = m.user(other(c))
    i = incoming(u)
    if i and i["host"] == opp.id:  # ikkalasi ham qayta o'ynashni bosdi
        return a_accept(u, {"id": i["id"]})
    x = new_invite(u, m.g, m.tc, other(c), opp, True)
    return x if isinstance(x, str) else None


# ------------------------------ o'qish ----------------------------------
_top = {}


def a_top(u, q):
    g = q.get("g") if q.get("g") in NAME else "c"
    wk = q.get("p") == "w"
    t = _top.get((g, wk))
    if not t or time.time() - t[0] > 10:
        with LOCK:
            pend = bool(_dirty)
        if pend:
            _write()
        if wk:
            top = eco.week_top(g)
        else:
            rows = DB.run([("SELECT id,name,photo,%s_r,%s_w,%s_w+%s_l+%s_d,eco FROM users WHERE %s_n>0 "
                            "ORDER BY %s_r DESC,id LIMIT 50" % ((g,) * 7), ())])[0]
            top = [dict(zip(("id", "name", "photo", "r", "w", "n"), r), **eco.deco(eco.read_eco(r[6]))) for r in rows]
        t = _top[(g, wk)] = (time.time(), top)
    if wk:
        k, mine = eco.week_rank(u, g)
        return {"top": t[1], "rank": k, "mine": mine, "left": eco.week_left(), "rewards": eco.CFG["week_rewards"],
                "min": eco.CFG["week_min"], "pts": [eco.CFG["win_points"], eco.CFG["draw_points"]]}
    return {"top": t[1], "rank": rank(u, g)}


def rank(u, g):
    if not u.st[g]["n"]:
        return None
    return DB.run([("SELECT COUNT(*) FROM users WHERE %s_n>0 AND (%s_r>? OR (%s_r=? AND id<?))" % (g, g, g),
                    (u.st[g]["r"], u.st[g]["r"], u.id))])[0][0][0] + 1


def a_profile(u, q):
    t = u if not isinstance(q.get("uid"), int) else load(q["uid"])
    if not t:
        return {"err": "O'yinchi topilmadi."}
    _write()
    rows = DB.run([(
        "SELECT x.id,x.g,x.kind,x.tc,x.wid,x.res,x.why,x.wd,x.bd,x.ended,x.mv,o.name FROM games x LEFT JOIN users o"
        " ON o.id=CASE WHEN x.wid=? THEN x.bid ELSE x.wid END"
        " WHERE (x.wid=? OR x.bid=?) AND x.ended IS NOT NULL AND x.res<>'x' ORDER BY x.ended DESC LIMIT 30",
        (t.id, t.id, t.id))])[0]
    games = []
    for r in rows:
        c = "w" if r[4] == t.id else "b"
        games.append({"id": r[0], "g": r[1], "kind": r[2], "tc": r[3], "col": c, "res": r[5], "why": r[6],
                      "delta": r[7] if c == "w" else r[8], "at": r[9], "mv": r[10], "opp": r[11] or "O'yinchi"})
    with LOCK:
        d = dict(t.card(), username=t.username, st=t.st, ach=t.eco["ach"], theme=eco.worn(t.eco, "theme"),
                 until=t.eco["vip"] if t is u and eco.is_vip(t.eco) else 0)
    return {"prof": d, "rank": {g: rank(t, g) for g in "cs"}, "games": games}


def a_friends(u, q):
    rows = DB.run([("SELECT u.%s FROM friends f JOIN users u ON u.id=f.b WHERE f.a=? LIMIT 100"
                    % USER_COLS.replace(",", ",u."), (u.id,))])[0]
    with LOCK:
        out = [(USERS.get(r[0]) or _row_user(r)).card() for r in rows]
    out.sort(key=_order)
    return {"list": out}


def _order(x):
    return ["on", AWAY, "pending", "game", "off"].index(x["status"]) + 5 * x["dnd"], x["name"].lower()


def a_players(u, q):
    """Hozir haqiqatan onlayn bo'lganlar."""
    with LOCK:
        out = [x.card() for x in USERS.values() if x is not u and x.online()]
    out.sort(key=_order)
    return {"list": out[:100], "n": len(out) + 1}


ACTS = {"find": a_find, "cancel": a_cancel, "accept": a_accept, "decline": a_decline, "move": a_move,
        "resign": a_resign, "draw": a_draw, "drawok": a_drawok, "drawno": a_drawno, "leave": a_leave,
        "rematch": a_rematch}
READS = {"sync": a_sync, "bye": a_bye, "open": a_open, "top": a_top, "profile": a_profile, "friends": a_friends,
         "players": a_players}
ACTS.update(eco.ACTS)
READS.update(eco.READS)


def handle(q):
    t = B.app_user(q.get("init"))
    if not t:
        return {"err": "Telegram ma'lumoti eskirgan. Ilovani yopib, botdan qayta och.", "auth": 1}
    if not READY:
        return {"err": "Server ishga tushyapti...", "net": 1}
    u = load(t["id"], True)
    photo = t.get("photo_url") or ""
    if not (isinstance(photo, str) and photo.startswith("https://t.me/") and len(photo) < 300):
        photo = ""
    info = (B.user_name(t), str(t.get("username") or "")[:40], photo)
    act = q.get("a")
    with LOCK:
        if (u.name, u.username, u.photo) != info or u.seen == 0 and act != "bye":
            u.name, u.username, u.photo = info
            u.save()
    if act in READS:
        return READS[act](u, q)
    if act == "invite":
        to = load(q["to"]) if isinstance(q.get("to"), int) else None
        with LOCK:
            touch(u)
            err = a_invite(u, q, to)
            return dict(view(u), err=err) if err else view(u)
    if act not in ACTS:
        return {"err": "Xato so'rov"}
    with LOCK:
        touch(u)
        err = ACTS[act](u, q)
        return dict(view(u), err=err) if err else view(u)


# ====================================================================
# SOAT VA TOZALASH
# ====================================================================
_last_count = 0


def tick():
    global _last_count
    now = time.time()
    with LOCK:
        for i in [i for i in INVITES.values() if i["exp"] < now]:
            drop_invite(i, "Taklifga javob bo'lmadi, muddati tugadi")
        for uid in [x for x in QUEUE if not USERS[x].online()]:
            QUEUE.pop(uid)
            USERS[uid].queue = None
        for uid, qe in sorted(QUEUE.items(), key=lambda x: x[1][2]):
            if uid not in QUEUE:
                continue
            if now - qe[2] > SEEK_LIMIT:
                QUEUE.pop(uid)
                USERS[uid].queue = None
                USERS[uid].tell("Hozircha raqib topilmadi. Birozdan keyin yana urinib ko'r")
            else:
                pair_up(USERS[uid])
        for m in list(MATCHES.values()):
            try:
                m.tick(now)
            except Exception:
                traceback.print_exc()
        live = [u for u in USERS.values() if u.online()]
        c = [len(live), sum(status(u) in ("on", AWAY) and not u.eco["dnd"] for u in live)]
        if c != COUNT and now - _last_count > 2:
            COUNT[:] = c
            _last_count = now
            for u in live:
                if not u.match():
                    u.bump()
        if len(USERS) > 20000:  # xotirani bo'shatish: oflayn va hech narsaga bog'lanmaganlar
            busy = {x for m in MATCHES.values() for x in m.p.values()} | {i["host"] for i in INVITES.values()} \
                | {i["to"] for i in INVITES.values()} | {k[1] for k in _dirty if k[0] == "u"}
            for uid in [x for x, u in USERS.items() if x not in busy and now - u.seen > 3600 and not u.polls][:5000]:
                del USERS[uid]


def _ticker():
    n = 0
    while True:
        time.sleep(1)
        n += 1
        if n % 30 == 0:
            try:
                eco.close_weeks()
            except Exception:
                traceback.print_exc()
        try:
            tick()
        except Exception:
            traceback.print_exc()


def _boot():
    global DB, READY
    wait = 1
    while True:
        try:
            url = os.environ.get("TURSO_DATABASE_URL", "").strip()
            if url:
                DB = TursoDb(url, os.environ.get("TURSO_AUTH_TOKEN", "").strip())
            else:
                here = os.path.dirname(os.path.abspath(__file__))
                DB = FileDb(os.environ.get("DB_PATH") or os.path.join(here, "data.db"))
                print("Baza: oddiy fayl. Render'da u server uxlaganda o'chadi, doimiy saqlash uchun Turso ulang "
                      "(OQING.md).", flush=True)
            migrate()
            eco.load_config()
            eco.close_weeks()
            live = DB.run([("SELECT st FROM games WHERE ended IS NULL", ())])[0]
            for (s,) in live:
                try:
                    s = json.loads(s)
                    for uid in s[4].values():
                        load(uid, True)
                    with LOCK:
                        restore(s)
                except (ValueError, IndexError, TypeError):
                    traceback.print_exc()
            break
        except Exception as e:
            print("Bazaga ulanib bo'lmadi:", type(e).__name__, e, flush=True)
            time.sleep(wait)
            wait = min(wait * 2, 30)
    READY = True
    threading.Thread(target=_writer, daemon=True).start()
    threading.Thread(target=_ticker, daemon=True).start()


def start(bot):
    global B
    B = bot
    eco.start(bot, sys.modules[__name__])
    threading.Thread(target=_boot, daemon=True).start()
