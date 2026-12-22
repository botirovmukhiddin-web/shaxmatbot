# -*- coding: utf-8 -*-
"""
Shaxmat va shashka Telegram boti.

Hech qanday qo'shimcha kutubxona kerak emas, faqat Python 3.9+.
Yonida online.py, economy.py va app.html fayllari turishi shart.
Token BOT_TOKEN nomli muhit o'zgaruvchisidan olinadi. Uni kodga yozmang!

O'yin holati xabarning o'zida (sarlavhadagi havolada) saqlanadi,
shuning uchun server o'chib yonsa ham o'yinlar yo'qolmaydi.
"""
import base64
import hashlib
import hmac
import html
import json
import os
import random
import signal
import sys
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import zlib
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import economy
import online

TOKEN = os.environ.get("BOT_TOKEN", "").strip()
BOT_NAME = ""  # ishga tushganda Telegramdan olinadi

# ====================================================================
# SHAXMAT QOIDALARI
# Taxta: 64 belgili ro'yxat, 0 = a8, 63 = h1. Oq - KATTA harf.
# Holat: (taxta, oq_yuradimi, rokirovka, en_passant, yarim_yurishlar)
# ====================================================================
START = "rnbqkbnrpppppppp" + "." * 32 + "PPPPPPPPRNBQKBNR"


def _rays(dirs, once=False):
    out = []
    for s in range(64):
        r, c = divmod(s, 8)
        rays = []
        for dr, dc in dirs:
            ray, y, x = [], r + dr, c + dc
            while 0 <= y < 8 and 0 <= x < 8:
                ray.append(y * 8 + x)
                if once:
                    break
                y, x = y + dr, x + dc
            if ray:
                rays.append(tuple(ray))
        out.append(tuple(rays))
    return out


ORT = ((1, 0), (-1, 0), (0, 1), (0, -1))
DIA = ((1, 1), (1, -1), (-1, 1), (-1, -1))
R_RAYS, B_RAYS, Q_RAYS = _rays(ORT), _rays(DIA), _rays(ORT + DIA)
KING = [tuple(x[0] for x in r) for r in _rays(ORT + DIA, True)]
KNIGHT = [tuple(x[0] for x in r) for r in _rays(
    ((1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)), True)]


def sq(name):
    return (8 - int(name[1])) * 8 + "abcdefgh".index(name[0])


def sqname(s):
    return "abcdefgh"[s % 8] + str(8 - s // 8)


def from_fen(fen):
    p = fen.split()
    b = []
    for ch in p[0].replace("/", ""):
        b += ["."] * int(ch) if ch.isdigit() else [ch]
    return (b, p[1] == "w", "" if p[2] == "-" else p[2],
            -1 if p[3] == "-" else sq(p[3]), 0)


def attacked(b, s, by_white):
    if by_white:
        n, k, rq, bq, p = "N", "K", "RQ", "BQ", "P"
        pr = 1
    else:
        n, k, rq, bq, p = "n", "k", "rq", "bq", "p"
        pr = -1
    for t in KNIGHT[s]:
        if b[t] == n:
            return True
    for t in KING[s]:
        if b[t] == k:
            return True
    r, c = divmod(s, 8)
    if 0 <= r + pr < 8:
        if c > 0 and b[(r + pr) * 8 + c - 1] == p:
            return True
        if c < 7 and b[(r + pr) * 8 + c + 1] == p:
            return True
    for ray in R_RAYS[s]:
        for t in ray:
            if b[t] != ".":
                if b[t] in rq:
                    return True
                break
    for ray in B_RAYS[s]:
        for t in ray:
            if b[t] != ".":
                if b[t] in bq:
                    return True
                break
    return False


def pseudo(st, caps=False):
    b, w, cas, ep, _ = st
    out = []
    for s in range(64):
        p = b[s]
        if p == "." or p.isupper() != w:
            continue
        k = p.lower()
        if k == "p":
            d = -8 if w else 8
            t = s + d
            last = t < 8 or t > 55
            proms = "qrbn" if last else ("",)
            if b[t] == "." and (last or not caps):
                for x in proms:
                    out.append((s, t, x))
                if s // 8 == (6 if w else 1) and b[t + d] == ".":
                    out.append((s, t + d, ""))
            for dc in (-1, 1):
                if 0 <= s % 8 + dc < 8:
                    q = t + dc
                    if q == ep or (b[q] != "." and b[q].isupper() != w):
                        for x in proms:
                            out.append((s, q, x))
        elif k in "nk":
            for t in (KNIGHT if k == "n" else KING)[s]:
                if b[t] == ".":
                    if not caps:
                        out.append((s, t, ""))
                elif b[t].isupper() != w:
                    out.append((s, t, ""))
            if k == "k" and not caps and cas:
                h = 60 if w else 4
                if s == h and not attacked(b, h, not w):
                    if ("K" if w else "k") in cas and b[h + 1] == b[h + 2] == "." \
                            and not attacked(b, h + 1, not w):
                        out.append((h, h + 2, ""))
                    if ("Q" if w else "q") in cas and b[h - 1] == b[h - 2] == b[h - 3] == "." \
                            and not attacked(b, h - 1, not w):
                        out.append((h, h - 2, ""))
        else:
            for ray in (R_RAYS if k == "r" else B_RAYS if k == "b" else Q_RAYS)[s]:
                for t in ray:
                    if b[t] == ".":
                        if not caps:
                            out.append((s, t, ""))
                    else:
                        if b[t].isupper() != w:
                            out.append((s, t, ""))
                        break
    return out


CORNER = {0: "q", 7: "k", 56: "Q", 63: "K"}


def make(st, m):
    b, w, cas, ep, half = st
    f, t, pr = m
    b = b[:]
    p = b[f]
    half = 0 if p in "Pp" or b[t] != "." else half + 1
    b[t], b[f] = p, "."
    nep = -1
    if p in "Pp":
        if t == ep:
            b[t + (8 if w else -8)] = "."
        elif abs(t - f) == 16:
            nep = (t + f) // 2
        if pr:
            b[t] = pr.upper() if w else pr
    elif p in "Kk":
        if abs(t - f) == 2:
            rf, rt = (t + 1, t - 1) if t > f else (t - 2, t + 1)
            b[rt], b[rf] = b[rf], "."
        cas = cas.replace("K", "").replace("Q", "") if w else cas.replace("k", "").replace("q", "")
    if cas:
        for x in (f, t):
            if x in CORNER:
                cas = cas.replace(CORNER[x], "")
    return (b, not w, cas, nep, half)


def in_check(st, white):
    return attacked(st[0], st[0].index("K" if white else "k"), not white)


def legal(st):
    return [m for m in pseudo(st) if not in_check(make(st, m), st[1])]


def poor_material(b):
    rest = [(x.lower(), (s // 8 + s % 8) % 2) for s, x in enumerate(b) if x not in ".Kk"]
    if len(rest) < 2:
        return not rest or rest[0][0] in "bn"
    return all(x == "b" for x, _ in rest) and len({c for _, c in rest}) == 1


# ----------------------- shaxmat bahosi --------------------------------
VAL = {"p": 100, "n": 320, "b": 330, "r": 500, "q": 900, "k": 0}


def _pst():
    T = {}
    for k in "pnbrqk":
        tab = []
        for s in range(64):
            r, c = divmod(s, 8)
            cen = 3.5 - max(abs(r - 3.5), abs(c - 3.5))  # 0 chet .. 3 markaz
            v = 0
            if k == "p":
                v = (6 - r) * 4 + (18 if c in (3, 4) and r in (3, 4) else 0)
                v += (6 - r) ** 2 if r < 4 else 0
                v -= 12 if c in (3, 4) and r == 6 else 0
            elif k == "n":
                v = cen * 14 - 25
            elif k == "b":
                v = cen * 7 - (12 if r == 7 else 0)
            elif k == "r":
                v = (18 if r == 1 else 0) + (6 if c in (3, 4) and r == 7 else 0)
            elif k == "q":
                v = cen * 3
            elif k == "k":
                v = -cen * 12 + (22 if r == 7 and c in (1, 2, 6) else 0) - (0 if r == 7 else 12)
            tab.append(int(v) + VAL[k])
        T[k.upper()] = tab
        T[k] = [-tab[s ^ 56] for s in range(64)]
    T["."] = [0] * 64
    return T


PST = _pst()


def chess_eval(b, w):
    v = 0
    n = 0
    for s in range(64):
        p = b[s]
        if p != ".":
            v += PST[p][s]
            n += 1
    if n <= 8:  # endshpil: raqib shohini chetga siqamiz
        wk, bk = b.index("K"), b.index("k")
        d = max(abs(wk // 8 - bk // 8), abs(wk % 8 - bk % 8))
        if abs(v) > 300:
            lose = bk if v > 0 else wk
            edge = max(abs(lose // 8 - 3.5), abs(lose % 8 - 3.5))
            v += int(edge * 15 - d * 8) * (1 if v > 0 else -1)
    return v if w else -v


class TimeUp(Exception):
    pass


MATE = 100000


class ChessAI:
    def __init__(self, seconds):
        self.end = time.time() + seconds

    def order(self, b, ms):
        def key(m):
            c = b[m[1]]
            return (10 * VAL[c.lower()] - VAL[b[m[0]].lower()] + 10000 if c != "." else 0) \
                + (9000 if m[2] == "q" else 0)
        ms.sort(key=key, reverse=True)
        return ms

    def quiet(self, st, a, z, d=0):
        if time.time() > self.end:
            raise TimeUp
        b, w = st[0], st[1]
        v = chess_eval(b, w)
        if v >= z or d > 5:
            return v
        a = max(a, v)
        for m in self.order(b, pseudo(st, True)):
            if b[m[1]] in "Kk":
                return MATE
            if b[m[1]] != "." and v + VAL[b[m[1]].lower()] + 150 < a and not m[2]:
                continue
            n = make(st, m)
            if in_check(n, w):
                continue
            x = -self.quiet(n, -z, -a, d + 1)
            if x >= z:
                return x
            a = max(a, x)
        return a

    def nega(self, st, depth, a, z, ply):
        if depth <= 0:
            return self.quiet(st, a, z)
        if time.time() > self.end:
            raise TimeUp
        if st[4] >= 100:
            return 0
        b, w = st[0], st[1]
        any_move = False
        for m in self.order(b, pseudo(st)):
            n = make(st, m)
            if in_check(n, w):
                continue
            any_move = True
            x = -self.nega(n, depth - 1, -z, -a, ply + 1)
            if x >= z:
                return x
            a = max(a, x)
        if not any_move:
            return -MATE + ply if in_check(st, w) else 0
        return a

    def scores(self, st, maxd, avoid=()):
        """Har bir yurishga aniq baho: [(baho, yurish)] kamayish tartibida."""
        ms = self.order(st[0], legal(st))
        res = [(0, m) for m in ms]
        for d in range(1, maxd + 1):
            cur, best = [], -10 ** 9
            try:
                for _, m in res:
                    n = make(st, m)
                    # 60 ball zaxira: tasodifiy tanlov uchun baholar aniq qolsin
                    x = -self.nega(n, d - 1, -10 ** 9, -(best - 60), 1)
                    if chess_hash(n) in avoid and x > 0:
                        x = 0
                    best = max(best, x)
                    cur.append((x, m))
            except TimeUp:
                if cur and d == 1:
                    res = cur
                break
            res = sorted(cur, key=lambda e: -e[0])
            if res[0][0] > MATE - 100:
                break
        return res


def ep_live(st):
    """En passant katagi faqat uni haqiqatan urish mumkin bo'lsa holatni o'zgartiradi."""
    ep = st[3]
    if ep < 0:
        return -1
    src = ep + (8 if st[1] else -8)
    for dc in (-1, 1):
        if 0 <= ep % 8 + dc < 8 and st[0][src + dc] == ("P" if st[1] else "p") \
                and not in_check(make(st, (src + dc, ep, "")), st[1]):
            return ep
    return -1


def chess_hash(st):
    s = "".join(st[0]) + str(st[1]) + st[2] + str(ep_live(st))
    return zlib.crc32(s.encode()) & 0xFFFFFF


def ck_hash(st):
    return zlib.crc32(("".join(st[0]) + str(st[1])).encode()) & 0xFFFFFF


def chess_pick(st, level, avoid=()):
    depth, secs, noise = {1: (1, 2, 90), 2: (2, 5, 15), 3: (4, 9, 5)}[level]
    res = ChessAI(secs).scores(st, depth, avoid)
    top = res[0][0]
    if level == 1 and top < MATE - 100 and random.random() < 0.2:
        return random.choice(res[:8])[1]
    return random.choice([m for x, m in res if x >= top - noise and (x > MATE - 100) == (top > MATE - 100)])


# ====================================================================
# SHASHKA (rus shashkasi) QOIDALARI
# w/b - oddiy tosh, W/B - damka, x - shu yurishda urilgan tosh
# Holat: (taxta, oq_yuradimi, davom_etuvchi_katak, yarim_yurishlar)
# Yurish: (qayerdan, qayerga, urilgan_katak yoki -1)
# ====================================================================
CSTART = "".join("." if (s // 8 + s % 8) % 2 == 0 or 24 <= s < 40 else ("b" if s < 24 else "w")
                 for s in range(64))
CK_VAL = {"w": 100, "W": 330, "b": -100, "B": -330, ".": 0, "x": 0}
FOE = {True: "bB", False: "wW"}


def ck_caps(b, s, w):
    p, foe, res = b[s], FOE[w], []
    if p in "wb":
        for ray in B_RAYS[s]:
            if len(ray) > 1 and b[ray[0]] in foe and b[ray[1]] == ".":
                res.append((s, ray[1], ray[0]))
        return res
    for ray in B_RAYS[s]:
        hit, land = -1, []
        for t in ray:
            if b[t] == ".":
                if hit >= 0:
                    land.append((s, t, hit))
            elif hit < 0 and b[t] in foe:
                hit = t
            else:
                break
        if len(land) > 1:  # davom ettirish mumkin bo'lgan katakka tushish shart
            more = []
            for m in land:
                n = b[:]
                n[s], n[m[1]], n[m[2]] = ".", p, "x"
                if ck_caps_any(n, m[1], w):
                    more.append(m)
            land = more or land
        res += land
    return res


def ck_caps_any(b, s, w):
    foe = FOE[w]
    king = b[s] in "WB"
    for ray in B_RAYS[s]:
        hit = False
        for i, t in enumerate(ray):
            if b[t] == ".":
                if hit:
                    return True
                if not king:
                    break
            elif not hit and b[t] in foe:
                hit = True
            else:
                break
    return False


def ck_moves(st, caps=False):
    b, w, cont, _ = st
    if cont >= 0:
        return ck_caps(b, cont, w)
    own = "wW" if w else "bB"
    mine = [s for s in range(64) if b[s] in own]
    res = []
    for s in mine:
        res += ck_caps(b, s, w)
    if res or caps:
        return res
    for s in mine:
        for ray in B_RAYS[s]:
            if b[s] in "wb":
                if (ray[0] < s) == w and b[ray[0]] == ".":
                    res.append((s, ray[0], -1))
            else:
                for t in ray:
                    if b[t] != ".":
                        break
                    res.append((s, t, -1))
    return res


def ck_make(st, m):
    b, w, _, half = st
    f, t, c = m
    b = b[:]
    p = b[f]
    half = 0 if c >= 0 or p in "wb" else half + 1
    b[f] = "."
    if p == "w" and t < 8:
        p = "W"
    elif p == "b" and t > 55:
        p = "B"
    b[t] = p
    if c >= 0:
        b[c] = "x"
        if ck_caps_any(b, t, w):
            return (b, w, t, half)
        b = ["." if x == "x" else x for x in b]
    return (b, not w, -1, half)


def ck_eval(b, w):
    v = 0
    for s in range(64):
        p = b[s]
        if p == "w":
            v += 100 + (7 - s // 8) * 3 + (6 if s > 55 else 0) + (3 if 2 <= s % 8 <= 5 else 0)
        elif p == "b":
            v -= 100 + (s // 8) * 3 + (6 if s < 8 else 0) + (3 if 2 <= s % 8 <= 5 else 0)
        elif p != ".":
            v += CK_VAL[p]
    return v if w else -v


class CheckersAI:
    def __init__(self, seconds):
        self.end = time.time() + seconds

    def nega(self, st, depth, a, z, ply):
        if time.time() > self.end:
            raise TimeUp
        ms = ck_moves(st)
        if not ms:
            return -MATE + ply
        if st[3] >= 30:
            return 0
        if depth <= 0 and (ms[0][2] < 0 or ply > 30):
            return ck_eval(st[0], st[1])
        for m in ms:
            n = ck_make(st, m)
            if n[1] == st[1]:
                x = self.nega(n, depth, a, z, ply + 1)
            else:
                x = -self.nega(n, depth - 1, -z, -a, ply + 1)
            if x >= z:
                return x
            a = max(a, x)
        return a

    def scores(self, st, maxd, avoid=()):
        res = [(0, m) for m in ck_moves(st)]
        if len(res) == 1:
            return res
        for d in range(1, maxd + 1):
            cur, best = [], -10 ** 9
            try:
                for _, m in res:
                    n = ck_make(st, m)
                    lo = best - 30
                    if n[1] == st[1]:
                        x = self.nega(n, d, lo, 10 ** 9, 1)
                    else:
                        x = -self.nega(n, d - 1, -10 ** 9, -lo, 1)
                        if x > 0 and ck_hash(n) in avoid:
                            x = 0
                    best = max(best, x)
                    cur.append((x, m))
            except TimeUp:
                if cur and d == 1:
                    res = cur
                break
            res = sorted(cur, key=lambda e: -e[0])
            if abs(res[0][0]) > MATE - 100:
                break
        return res


def ck_pick(st, level, avoid=()):
    depth, secs, noise = {1: (1, 2, 25), 2: (3, 4, 6), 3: (8, 8, 2)}[level]
    res = CheckersAI(secs).scores(st, depth, avoid)
    top = res[0][0]
    return random.choice([m for x, m in res if x >= top - noise])


# ====================================================================
# O'YIN HOLATI (xabar ichida saqlanadi)
# g: c shaxmat / s shashka      m: a = AI, l = ustoz bilan, f = do'st, t = dars
# b taxta, w kim yuradi, c rokirovka, e en passant, h yarim yurish, k davom
# n versiya, r takrorlanish, i o'yin raqami, L daraja, me o'yinchi rangi
# p = [oq id, oq xabar, oq ism, qora id, qora xabar, qora ism]
# ====================================================================
def pack(g):
    raw = json.dumps(g, separators=(",", ":"), ensure_ascii=False).encode()
    return base64.urlsafe_b64encode(zlib.compress(raw, 9)).decode().rstrip("=")


def unpack(s):
    raw = base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))
    return json.loads(zlib.decompress(raw).decode())


def state_from_message(msg):
    for e in msg.get("entities", []):
        if e.get("type") == "text_link" and "g=" in e.get("url", ""):
            q = urllib.parse.parse_qs(urllib.parse.urlparse(e["url"]).query)
            if "g" in q:
                return unpack(q["g"][0])
    return None


def new_game(kind, mode, **kw):
    g = {"g": kind, "m": mode, "b": START if kind == "c" else CSTART, "w": 1,
         "c": "KQkq", "e": -1, "h": 0, "k": -1, "n": 0, "r": [],
         "i": random.randrange(1, 10 ** 9)}
    g.update(kw)
    if mode != "t":
        g["r"] = [g_hash(g)]
    return g


def g_hash(g):
    return chess_hash(tup(g)) if g["g"] == "c" else ck_hash(tup(g))


def tup(g):
    if g["g"] == "c":
        return (list(g["b"]), bool(g["w"]), g["c"], g["e"], g["h"])
    return (list(g["b"]), bool(g["w"]), g["k"], g["h"])


def g_moves(g):
    if g.get("over"):
        return []
    return legal(tup(g)) if g["g"] == "c" else ck_moves(tup(g))


GL = {"K": "♔", "Q": "♕", "R": "♖", "B": "♗", "N": "♘", "P": "♙",
      "k": "♚", "q": "♛", "r": "♜", "b": "♝", "n": "♞", "p": "♟"}
GC = {"w": "⚪", "W": "🟡", "b": "⚫", "B": "🔴", "x": "✖️"}


def glyph(g, p):
    return GL[p] + "\ufe0e" if g["g"] == "c" else GC[p]


def mv_text(g, m):
    p = g["b"][m[0]]
    sep = "–" if (g["g"] == "s" and m[2] < 0) or (g["g"] == "c" and g["b"][m[1]] == ".") else "×"
    pr = "=" + GL[m[2].upper()] if g["g"] == "c" and m[2] else ""
    return "%s %s%s%s%s" % (glyph(g, p), sqname(m[0]), sep, sqname(m[1]), pr)


def g_apply(g, m):
    """Yurishni bajaradi va o'yin tugaganini tekshiradi."""
    txt = mv_text(g, m)
    was = g["w"]
    if g["g"] == "c":
        st = make(tup(g), m)
        g["b"], g["w"], g["c"], g["e"], g["h"] = "".join(st[0]), int(st[1]), st[2], st[3], st[4]
        g["r"] = (g["r"] if st[4] else [])[1 - g.get("rl", 24):] + [chess_hash(st)]
        if not legal(st):
            if in_check(st, st[1]):
                g["over"] = ["w" if was else "b", "mot"]
            else:
                g["over"] = ["d", "pot"]
        elif st[4] >= 100:
            g["over"] = ["d", "50 yurish qoidasi"]
        elif poor_material(st[0]):
            g["over"] = ["d", "mot qilishga dona yetmaydi"]
        elif g["r"].count(g["r"][-1]) >= 3:
            g["over"] = ["d", "holat 3 marta takrorlandi"]
    else:
        st = ck_make(tup(g), m)
        g["b"], g["w"], g["k"], g["h"] = "".join(st[0]), int(st[1]), st[2], st[3]
        if st[2] < 0:
            g["r"] = (g["r"] if st[3] else [])[1 - g.get("rl", 24):] + [ck_hash(st)]
        if not ck_moves(st):
            g["over"] = ["w" if was else "b", "raqibda yurish qolmadi"]
        elif st[3] >= 30:
            g["over"] = ["d", "15 yurish faqat damkalar yurdi"]
        elif st[2] < 0 and g["r"].count(g["r"][-1]) >= 3:
            g["over"] = ["d", "holat 3 marta takrorlandi"]
    g["lm"] = [m[0], m[1]]
    g["lt"] = txt
    g["n"] += 1
    g.pop("do", None)
    return g


# ====================================================================
# DARSLAR
# (sarlavha, matn, FEN, to'g'ri yurishlar yoki "mot", topshiriq)
# ====================================================================
LESSONS = [
    ("Taxta va maqsad",
     "Shaxmat 64 katakda o'ynaladi. Ustunlar a–h harflari, qatorlar 1–8 raqamlari bilan belgilanadi. "
     "Birinchi oq yuradi.\n\nMaqsad raqib shohini <b>mot</b> qilish: shohga hujum qilingan va u qochib qutulolmaydi.\n\n"
     "Donalar qiymati: ♙ piyoda 1, ♘ ot 3, ♗ fil 3, ♖ ruh 5, ♕ farzin 9. Shoh bebaho.",
     "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq -", ["e2e4"],
     "Shoh oldidagi piyodani e2 dan e4 ga yur. Avval piyodani, keyin yashil katakni bos."),
    ("♖ Ruh",
     "Ruh to'g'ri chiziq bo'ylab yuradi: oldinga, orqaga, chapga, o'ngga, istagancha katak. "
     "Boshqa donalar ustidan sakrab o'tolmaydi.\n\nRaqib donasi turgan katakka borsa, uni uradi.",
     "4k3/8/8/3p4/8/8/8/3RK3 w - -", ["d1d5"], "Ruh bilan qora piyodani ur."),
    ("♗ Fil",
     "Fil faqat diagonal (qiyshiq) yuradi, istagancha katak. Oq katakdagi fil doim oq kataklarda, "
     "qora katakdagisi doim qora kataklarda qoladi.",
     "4k3/8/6p1/8/8/8/2B5/4K3 w - -", ["c2g6"], "Fil bilan qora piyodani ur."),
    ("♕ Farzin",
     "Farzin eng kuchli dona: ham ruhdek to'g'ri, ham fildek diagonal yuradi.\n\n"
     "Uni o'yin boshida shoshilib chiqarma, raqib unga hujum qilib vaqt yutadi.",
     "4k3/8/8/7r/8/8/8/3QK3 w - -", ["d1h5"], "Farzin bilan himoyasiz ruhni ur."),
    ("♘ Ot va vilka",
     "Ot «Г» shaklida yuradi: 2 katak to'g'ri va 1 katak yonga. U boshqa donalar ustidan sakray oladigan yagona dona.\n\n"
     "Bitta dona bir vaqtda ikkita donaga hujum qilsa, bu <b>vilka</b> deyiladi. Ot vilkasi juda xavfli.",
     "r3k3/8/8/3N4/8/8/8/4K3 w - -", ["d5c7"], "Ot bilan bir vaqtda shohga va ruhga hujum qil."),
    ("♙ Piyoda",
     "Piyoda oldinga 1 katak yuradi, birinchi yurishida 2 katak ham mumkin. Lekin u <b>diagonal</b> uradi. Orqaga yurmaydi.\n\n"
     "Oxirgi qatorga yetsa, boshqa donaga aylanadi. Odatda farzin tanlanadi.",
     "8/P7/8/8/8/4k3/8/4K3 w - -", ["a7a8q"], "Piyodani oxirgi qatorga olib borib, farzinga aylantir."),
    ("♔ Shoh va rokirovka",
     "Shoh istalgan tomonga 1 katak yuradi, lekin hujum ostidagi katakka borolmaydi.\n\n"
     "<b>Rokirovka</b>: shoh ruh tomonga 2 katak suriladi, ruh esa uning narigi yoniga o'tadi. Shartlari: ikkalasi hali yurmagan, "
     "oralari bo'sh, shoh shah ostida emas va hujumdagi katakdan o'tmaydi. Bu shohni xavfsiz joyga yashiradi.",
     "4k3/8/8/8/8/8/5PPP/4K2R w K -", ["e1g1"], "Rokirovka qil: shohni e1 dan g1 ga yur."),
    ("Shahdan qutulish",
     "Shohga hujum qilinsa, bu <b>shah</b>. Undan 3 xil yo'l bilan qutulasan:\n\n"
     "1. Shohni olib qochish\n2. Shah bergan donani urish\n3. Orasiga dona qo'yib to'sish",
     "4k3/8/8/8/4r3/8/3B4/4K3 w - -", ["d2e3"], "Ruh shah beryapti. Fil bilan yo'lini to's."),
    ("Mot: oxirgi qator",
     "Shah berildi-yu, qutulishning hech bir yo'li yo'q bo'lsa, bu <b>mot</b> va o'yin tugaydi.\n\n"
     "Ko'p uchraydigan mot: shoh o'z piyodalari orqasida qamalib qoladi.",
     "6k1/5ppp/8/8/8/8/5PPP/R5K1 w - -", "mot", "Bir yurishda mot qil."),
    ("Farzin bilan mot va pot",
     "Farzin raqib shohini o'z shohing yordamida chetga siqib mot qiladi.\n\n"
     "Ehtiyot bo'l: raqib shohi shah ostida bo'lmay, lekin hech qanday yurishi qolmasa, bu <b>pot</b> va durang bo'ladi.",
     "7k/8/6K1/8/8/8/8/2Q5 w - -", "mot", "Bir yurishda mot qil."),
    ("Yo'l-yo'lakay urish",
     "Raqib piyodasi 2 katak yurib, sening piyodangning yoniga kelib to'xtasa, uni go'yo 1 katak yurgandek urishing mumkin "
     "(en passant). Bu faqat darhol, keyingi yurishda mumkin.",
     "4k3/8/8/3pP3/8/8/8/4K3 w - d6", ["e5d6"], "Qora hozir d7–d5 yurdi. Uni yo'l-yo'lakay ur."),
    ("O'yin boshi (debyut)",
     "Debyutda 3 ta oltin qoida:\n\n1. Markazni egalla (e4, d4)\n2. Ot va fillarni tez chiqar\n3. Erta rokirovka qil\n\n"
     "Bitta donani qayta-qayta yurma va farzinni shoshilib chiqarma.",
     "rnbqkbnr/pppp1ppp/8/4p3/4P3/8/PPPP1PPP/RNBQKBNR w KQkq -", ["g1f3"],
     "Otni shunday chiqarki, u e5 dagi piyodaga hujum qilsin."),
    ("Bog'lash",
     "Dona qimmatroq donani to'sib turgani uchun yurolmay qolsa, u <b>bog'langan</b> deyiladi. "
     "Orqasida shoh tursa, u umuman yurolmaydi.",
     "4k3/8/2n5/8/8/8/8/4KB2 w - -", ["f1b5"], "Fil bilan c6 dagi otni shohiga bog'la."),
    ("Masala: bolalar moti",
     "Yangi o'ynovchilar ko'p tushadigan tuzoq. f7 piyodasini boshida faqat shoh himoya qiladi, shu uchun u zaif nuqta.",
     "r1bqkb1r/pppp1ppp/2n2n2/4p2Q/2B1P3/8/PPPP1PPP/RNB1K1NR w KQkq -", "mot", "Bir yurishda mot qil."),
    ("Masala: bo'g'iq mot",
     "Shohni ba'zan o'z donalari qamab qo'yadi. Bunday paytda bitta ot yetarli.",
     "6rk/6pp/8/6N1/8/8/8/6K1 w - -", "mot", "Bir yurishda mot qil."),
]


def lesson_game(i):
    b, w, c, e, _ = from_fen(LESSONS[i][2])
    return new_game("c", "t", b="".join(b), w=int(w), c=c, e=e, T=i, me="w")


def lesson_ok(g, m):
    want = LESSONS[g["T"]][3]
    if want == "mot":
        n = make(tup(g), m)
        return not legal(n) and in_check(n, n[1])
    return sqname(m[0]) + sqname(m[1]) + m[2] in want


# ====================================================================
# TELEGRAM
# ====================================================================
def api(method, **params):
    url = "https://api.telegram.org/bot%s/%s" % (TOKEN, method)
    data = json.dumps(params).encode()
    for attempt in range(3):
        req = urllib.request.Request(url, data, {"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=65) as r:
                return json.load(r)
        except urllib.error.HTTPError as e:
            try:
                res = json.load(e)
            except Exception:
                res = {"ok": False, "description": "HTTP %s" % e.code}
            wait = res.get("parameters", {}).get("retry_after")
            if wait and wait <= 20 and attempt < 2:
                time.sleep(wait + 0.5)
                continue
            return res
        except Exception as e:
            err = type(e).__name__
            if method == "getUpdates":
                break
            time.sleep(1 + attempt)
    return {"ok": False, "description": "tarmoq xatosi: " + err}


def plain_kb(kb):
    """Eski serverlar uchun: rangsiz va bo'sh belgisiz klaviatura."""
    return [[{k: ("·" if v == EMPTY else v) for k, v in b.items() if k != "style"} for b in row] for row in kb]


def _deliver(method, kb, **p):
    p.update(parse_mode="HTML", link_preview_options={"is_disabled": True})
    res = api(method, reply_markup={"inline_keyboard": kb}, **p)
    d = res.get("description", "").lower()
    if not res.get("ok") and ("button" in d or "style" in d or "keyboard" in d):
        res = api(method, reply_markup={"inline_keyboard": plain_kb(kb)}, **p)
    if not res.get("ok") and "not modified" not in d:
        print(method, "xato:", res.get("description"), flush=True)
    return res


def send(chat, text, kb=()):
    return _deliver("sendMessage", list(kb), chat_id=chat, text=text)


def edit(chat, mid, text, kb=()):
    return _deliver("editMessageText", list(kb), chat_id=chat, message_id=mid, text=text)


def btn(text, data, style=None):
    b = {"text": text, "callback_data": data}
    if style:
        b["style"] = style
    return b


EMPTY = "\u2800"
LEVEL = {1: "Oson", 2: "O'rta", 3: "Qiyin"}


def esc(s):
    return html.escape(str(s))


def board_kb(g, view, sel=None):
    """view: 'w' yoki 'b' - kim tomondan ko'rinadi. sel: tanlangan katak."""
    b = g["b"]
    targets = {}
    if sel is not None:
        targets = {m[1]: m for m in g_moves(g) if m[0] == sel}
    rows = []
    for r in range(8):
        row = []
        for c in range(8):
            s = r * 8 + c
            if view == "b":
                s = 63 - s
            p = b[s]
            style = None
            if p == ".":
                t = "·" if (s // 8 + s % 8) % 2 else EMPTY
            else:
                t = glyph(g, p)
                if g["g"] == "c" and p.islower():
                    style = "primary"
            data = "s|%d" % s
            if s in targets:
                data = "m|%d|%d" % (sel, s)
                if p == ".":
                    t, style = "●", "success"
                else:
                    t, style = "×" + t, "danger"
            elif s == sel:
                style, data = "success", "x"
            elif sel is None and s == (g.get("lm") or [0, -1])[1]:
                style = "success"
            row.append(btn(t, data, style))
        rows.append(row)
    return rows


def side(w):
    return "w" if w else "b"


def title(g, text):
    return '<a href="https://t.me/%s?g=%s">%s</a>' % (BOT_NAME, pack(g), text)


def game_text(g, view, note=""):
    chess = g["g"] == "c"
    icon = "♟ Shaxmat" if chess else "⚫ Shashka"
    if g["m"] == "t":
        i = g["T"]
        L = LESSONS[i]
        t = title(g, "🎓 %d-dars" % (i + 1)) + " <b>%s</b>\n\n%s\n\n🎯 <b>Topshiriq:</b> %s" % (L[0], L[1], L[4])
        return t + ("\n\n" + note if note else "")
    if g["m"] == "f":
        who = "⚪ %s — ⚫ %s" % (esc(g["p"][2]), esc(g["p"][5]))
    else:
        nm = "Ustoz bilan o'yin" if g["m"] == "l" else "Kompyuter, " + LEVEL[g["L"]].lower() + " daraja"
        who = nm + ". Sen: " + ("⚪ oq" if g["me"] == "w" else "⚫ qora")
    out = [title(g, icon), who, ""]
    if g.get("lt"):
        out.append("Oxirgi yurish: " + g["lt"])
    if g.get("over"):
        w, why = g["over"]
        if w == "d":
            out.append("🤝 <b>Durang</b> (%s)" % why)
        elif w == view:
            out.append("🏆 <b>G'alaba! Tabriklayman!</b> (%s)" % why)
        else:
            out.append("🏁 <b>Bu safar yutqazding</b> (%s)" % why)
    else:
        mine = side(g["w"]) == view
        if chess and in_check(tup(g), bool(g["w"])):
            out.append("❗️ <b>Shah!</b>")
        if g["g"] == "s" and mine and g_moves(g)[0][2] >= 0:
            out.append("❗️ <b>Urish majburiy</b>")
        if mine:
            out.append("👉 <b>Sening navbating</b> (%s)" % ("oq" if g["w"] else "qora"))
        else:
            out.append("🤖 O'ylayapman..." if g["m"] != "f" else "⏳ Raqib o'ylayapti")
        if g.get("do"):
            out.append("🤝 Sen durang taklif qilding" if g["do"] == view else "🤝 <b>Raqib durang taklif qilyapti</b>")
    if note:
        out += ["", note]
    if not chess:
        out += ["", "🟡 oq damka, 🔴 qora damka"]
    return "\n".join(out)


def game_kb(g, view, sel=None):
    kb = board_kb(g, view, sel)
    if g["m"] == "t":
        i = g["T"]
        nav = []
        if i:
            nav.append(btn("⬅️ Oldingi", "L|%d" % (i - 1)))
        if i + 1 < len(LESSONS):
            nav.append(btn("Keyingi ➡️", "L|%d" % (i + 1), "success" if g.get("over") else None))
        kb.append(nav)
        kb.append([btn("📚 Darslar", "lessons"), btn("🏠 Menyu", "menu")])
    elif g.get("over"):
        if g["m"] == "f":
            kb.append([btn("👥 Yangi do'st o'yini", "f|" + g["g"])])
        else:
            kb.append([btn("🔄 Yana o'ynash", "go|%s|%s|%d|%s" % (g["g"], g["m"], g["L"], g["me"]))])
        kb.append([btn("🏠 Menyu", "menu")])
    elif g["m"] == "f":
        if g.get("do") and g["do"] != view:
            kb.append([btn("✅ Durangga roziman", "drawok", "success")])
        kb.append([btn("🤝 Durang", "draw"), btn("🏳 Taslim", "resign")])
    else:
        row = [btn("💡 Maslahat", "hint")]
        if g.get("u"):
            row.append(btn("↩️ Qaytarish", "undo"))
        kb.append(row + [btn("🏳 Taslim", "resign")])
    return kb


# ----------------------------- menyular ---------------------------------
MENU_TEXT = ("<b>♟ SINDAR ARENA</b>\n\nKompyuter bilan mashq qil, do'stingni o'yinga chaqir yoki "
             "shaxmatni noldan o'rgan.\n\nNimadan boshlaymiz?")
MENU_KB = [
    [btn("♟ Shaxmat: kompyuter", "a|c"), btn("⚫ Shashka: kompyuter", "a|s")],
    [btn("👥 Shaxmat: do'st", "f|c"), btn("👥 Shashka: do'st", "f|s")],
    [btn("🎓 Shaxmatni o'rganish", "lessons", "success")],
    [btn("🧑‍🏫 Ustoz bilan shaxmat", "go|c|l|1|w")],
    [btn("❓ Qoidalar va yordam", "help")],
]
BACK = [btn("🏠 Menyu", "menu")]
HELP = ("<b>Qanday yuriladi?</b>\nAvval o'z donangni bos, keyin yashil (●) yoki qizil (×) katakni bos. "
        "Qizil katak raqib donasini urishni bildiradi.\n\n"
        "<b>Donalarni ajratish</b>\nShaxmatda qora donalar ko'k tugmada turadi. Ranglar ko'rinmasa, Telegramni yangila.\n\n"
        "<b>Shashka</b> (rus shashkasi)\n• Urish majburiy, orqaga ham uriladi\n"
        "• Ketma-ket urish mumkin bo'lsa, oxirigacha urasan\n"
        "• Oxirgi qatorga yetgan tosh damka bo'ladi va diagonal bo'ylab uzoqqa yuradi\n"
        "• Yurishi qolmagan tomon yutqazadi\n\n"
        "<b>Ustoz bilan shaxmat</b>\nHar yurishingni baholab, yaxshirog'i bo'lsa ko'rsatadi.\n\n"
        "<b>Do'st bilan</b>\nBot havola beradi, do'sting uni bossa o'yin boshlanadi.\n\n"
        "Bot biroz kech javob bersa, bu server uyg'onayotgani. Bir daqiqa kut.")


def sign(kind, uid, col):
    k = ("%s_%s_%s" % (kind, uid, col)).encode()
    return hmac.new(TOKEN.encode(), k, hashlib.sha256).hexdigest()[:10]


def invite(kind, uid, col):
    link = "https://t.me/%s?start=%s_%s_%s_%s" % (BOT_NAME, kind, uid, col, sign(kind, uid, col))
    nm = "shaxmat" if kind == "c" else "shashka"
    share = "https://t.me/share/url?" + urllib.parse.urlencode(
        {"url": link, "text": "Kel, %s o'ynaymiz! Havolani bos:" % nm}, quote_via=urllib.parse.quote)
    text = ("👥 <b>Do'st bilan %s</b>\n\nShu havolani do'stingga yubor. U bosib «Start» desa, "
            "taxta ikkalangizga ham keladi.\n\n%s" % (nm, link))
    return text, [[{"text": "📤 Do'stga yuborish", "url": share, "style": "success"}], BACK]


def lessons_menu():
    kb = [[btn("%d. %s" % (i + 1, L[0]), "L|%d" % i)] for i, L in enumerate(LESSONS)]
    return ("🎓 <b>Shaxmat darslari</b>\n\nHar darsda qisqa tushuntirish va taxtada bajariladigan topshiriq bor. "
            "Yangi bo'lsang, 1-darsdan boshla."), kb + [BACK]


# ====================================================================
# MINI APP (app.html) UCHUN SERVER QISMI
# Onlayn o'yinlar, takliflar, reyting va baza online.py faylida.
# ====================================================================
BASE = os.environ.get("RENDER_EXTERNAL_URL", "").rstrip("/")
APP_TEXT = ("<b>♟ SINDAR ARENA</b>\n\nKompyuter, do'sting yoki tasodifiy raqib bilan o'yna, "
            "shaxmatni noldan o'rgan. Ilovani ochish uchun tugmani bos.")
A64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
MAIN_APP = False  # BotFather'da Main Mini App yoqilganmi (getMe aytadi)


def app_btn(text, ref=""):
    url = BASE + "/app" + ("?" + urllib.parse.urlencode({"ref": ref}) if ref else "")
    return {"text": text, "web_app": {"url": url}, "style": "success"}


def mac(kind, data, n=24):
    return hmac.new(TOKEN.encode(), (kind + ":" + data).encode(), hashlib.sha256).hexdigest()[:n]


def app_user(init):
    """Telegram imzosini tekshiradi va foydalanuvchini qaytaradi."""
    try:
        d = dict(urllib.parse.parse_qsl(init, keep_blank_values=True))
        got = d.pop("hash")
        chk = "\n".join("%s=%s" % x for x in sorted(d.items()))
        key = hmac.new(b"WebAppData", TOKEN.encode(), hashlib.sha256).digest()
        good = hmac.new(key, chk.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(got.encode(), good.encode()) or time.time() - int(d["auth_date"]) > 3 * 86400:
            return None
        u = json.loads(d["user"])
        return u if isinstance(u, dict) and isinstance(u.get("id"), int) else None
    except (KeyError, ValueError, TypeError, AttributeError):
        return None


def room_apply(g, c):
    """Mini App yurishi (3 belgi) faqat qoidaga mos bo'lsa bajariladi."""
    f, t, x = A64.index(c[0]), A64.index(c[1]), c[2]
    for m in g_moves(g):
        if m[0] == f and m[1] == t and (g["g"] == "s" or (m[2] or "-") == x):
            g_apply(g, m)
            return
    raise ValueError("yurish")


def app_link(ref):
    """Main Mini App yoqilgan bo'lsa havola ilovani to'g'ridan-to'g'ri ochadi, aks holda bot orqali."""
    return "https://t.me/%s?%s=%s" % (BOT_NAME, "startapp" if MAIN_APP else "start", ref)


def app_join(chat, ref):
    text = online.ref_text(ref) if BASE else None
    if not text:
        return send(chat, "Bu havola eskirgan yoki noto'g'ri. Do'stingdan yangisini so'ra.",
                    [[app_btn("🎮 Ilovani ochish")]] if BASE else [BACK])
    send(chat, text, [[app_btn("🎮 Taklifni ko'rish", ref)]])


_page = None


def app_page():
    global _page
    if _page is None:
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "app.html"), encoding="utf-8") as f:
            data = json.dumps(LESSONS, ensure_ascii=False).replace("</", "<\\/")
            _page = f.read().replace("/*LESSONS*/[]", data)
    return _page


# -------------------------- xabarlarni qayta ishlash ---------------------
_locks, _lock_guard, LAST = {}, threading.Lock(), {}


def lock_for(gid):
    with _lock_guard:
        if len(_locks) > 5000:
            for k in [k for k, v in _locks.items() if not v.locked()]:
                del _locks[k]
        if len(LAST) > 20000:
            LAST.clear()
        return _locks.setdefault(gid, threading.Lock())


def user_name(u):
    return (u.get("first_name") or "O'yinchi")[:20]


def on_message(msg):
    if msg["chat"]["type"] != "private":
        if msg.get("text", "").startswith("/start"):
            send(msg["chat"]["id"], "Men shaxsiy chatda ishlayman: https://t.me/" + BOT_NAME)
        return
    if "successful_payment" in msg or "refunded_payment" in msg:
        return economy.paid(msg)
    chat, text = msg["chat"]["id"], msg.get("text", "")
    if text.startswith("/") and economy.command(chat, msg["from"]["id"], text):
        return
    if text.startswith("/start ") and text.count("_") == 3:
        return join(msg, text.split(None, 1)[1])
    if text.startswith("/start r_"):
        # eski versiyadagi havola: r_o'yin_mezbon_rang_tasodif_imzo
        try:
            body, sig = text.split(None, 1)[1][2:].rsplit("_", 1)
            good = hmac.compare_digest(sig.encode(), mac("room", body, 12).encode())
            return app_join(chat, online.my_ref(int(body.split("_")[1])) if good else "")
        except (ValueError, IndexError):
            return app_join(chat, "")
    if text[:8] in ("/start u", "/start i"):
        return app_join(chat, text.split(None, 1)[1])
    if text.startswith("/darslar"):
        return send(chat, *lessons_menu())
    if text.startswith("/yordam") or text.startswith("/help"):
        return send(chat, HELP, [BACK])
    if BASE:
        # eski pastki tugmalarni olib tashlaymiz va ilovani ochadigan tugmani beramiz
        api("sendMessage", chat_id=chat, text="Salom, %s! 👋" % user_name(msg["from"]),
            reply_markup={"remove_keyboard": True})
        send(chat, APP_TEXT, [[app_btn("🎮 O'yinni ochish")], [btn("💬 Chatning o'zida o'ynash", "menu")]])
        return
    send(chat, MENU_TEXT, MENU_KB)


def join(msg, code):
    chat, me = msg["chat"]["id"], msg["from"]
    kind, uid, col, sig = code.split("_")
    if kind not in ("c", "s") or not hmac.compare_digest(sig.encode(), sign(kind, uid, col).encode()):
        return send(chat, "Bu havola noto'g'ri. Do'stingdan yangisini so'ra.", [BACK])
    uid = int(uid)
    if uid == me["id"]:
        return send(chat, "Bu sening o'z havolang. Uni do'stingga yubor.", [BACK])
    info = api("getChat", chat_id=uid)
    if not info.get("ok"):
        return send(chat, "Do'sting botni to'xtatgan ko'rinadi. Undan qayta /start bosishni so'ra.", [BACK])
    if col == "r":
        col = random.choice("wb")
    host = [uid, 0, user_name(info["result"])]
    guest = [me["id"], 0, user_name(me)]
    g = new_game(kind, "f", p=host + guest if col == "w" else guest + host)
    LAST[g["i"]] = g["n"]
    hv = col
    gv = "b" if col == "w" else "w"
    # ikkala xabar raqami ham kerak: avval mehmonga, keyin mezbonga, so'ng mehmonnikini yangilaymiz
    r1 = send(chat, game_text(g, gv), game_kb(g, gv))
    if not r1.get("ok"):
        return
    g["p"][1 if gv == "w" else 4] = r1["result"]["message_id"]
    r2 = send(uid, game_text(g, hv, "%s o'yinga qo'shildi!" % esc(guest[2])), game_kb(g, hv))
    if not r2.get("ok"):
        return edit(chat, r1["result"]["message_id"], "Do'stingga xabar yuborib bo'lmadi. U botni bloklagan bo'lishi mumkin.", [BACK])
    g["p"][1 if hv == "w" else 4] = r2["result"]["message_id"]
    edit(chat, r1["result"]["message_id"], game_text(g, gv), game_kb(g, gv))


def push_friend(g, view, mid):
    """view - harakat qilgan o'yinchi. Raqibga yangi xabar boradi (bildirishnoma uchun)."""
    LAST[g["i"]] = g["n"]
    w = view == "w"
    g["p"][1 if w else 4] = mid
    me, other = (0, 3) if w else (3, 0)
    ov = "b" if w else "w"
    old = g["p"][other + 1]
    r = send(g["p"][other], game_text(g, ov), game_kb(g, ov))
    note = ""
    if r.get("ok"):
        g["p"][other + 1] = r["result"]["message_id"]
        if old and not api("deleteMessage", chat_id=g["p"][other], message_id=old).get("ok"):
            edit(g["p"][other], old, "⬇️ Taxta pastda")
    elif not g.get("over"):
        note = "⚠️ Raqibga xabar yetib bormadi, u botni bloklagan bo'lishi mumkin."
    edit(g["p"][me], mid, game_text(g, view, note), game_kb(g, view))


def ai_turn(g, chat, mid, note=""):
    LAST[g["i"]] = g["n"]
    me = g["me"]
    if not g.get("over") and side(g["w"]) != me:
        edit(chat, mid, game_text(g, me, note), board_kb(g, me))
        while not g.get("over") and side(g["w"]) != me:
            if g["g"] == "c":
                m = chess_pick(tup(g), g["L"], g["r"])
            else:
                m = ck_pick(tup(g), g["L"], g["r"])
            g_apply(g, m)
        LAST[g["i"]] = g["n"]
    edit(chat, mid, game_text(g, me, note), game_kb(g, me))


def coach(g, m):
    """O'quvchi yurishini eng yaxshi yurish bilan solishtiradi."""
    st = tup(g)
    res = ChessAI(4).scores(st, 2)
    best, bm = res[0]
    mine = next(x for x, y in res if y == m)
    loss = best - mine
    if m == bm or loss < 40:
        return "🧑‍🏫 👍 Yaxshi yurish!"
    b = mv_text(g, bm)
    if best > MATE - 100:
        return "🧑‍🏫 Motni o'tkazib yubording: %s" % b
    if mine < -MATE + 100:
        return "🧑‍🏫 ⚠️ Bu yurishdan keyin raqib mot qila oladi! Yaxshirog'i: %s" % b
    if loss >= 200:
        return "🧑‍🏫 ⚠️ Xato: bu yurish dona yo'qotishga olib keladi. Yaxshirog'i: %s\n«Qaytarish»ni bosib qayta urinib ko'r." % b
    return "🧑‍🏫 Yomon emas, lekin bundan kuchlirog'i bor edi: %s" % b


def on_callback(cq):
    data, msg = cq.get("data", ""), cq.get("message")
    toast = {}
    try:
        if msg and "chat" in msg and msg.get("date"):
            toast["text"] = handle(cq, data, msg) or ""
        else:
            toast["text"] = "Bu xabar eskirgan. /start bosing."
    finally:
        api("answerCallbackQuery", callback_query_id=cq["id"], **toast)


def handle(cq, data, msg):
    chat, mid, a = msg["chat"]["id"], msg["message_id"], data.split("|")
    cmd = a[0]
    # --- menyular ---
    if cmd == "menu":
        g = state_from_message(msg)
        if g:  # tugagan o'yin yoki dars xabarini saqlab qolamiz
            send(chat, MENU_TEXT, MENU_KB)
        else:
            edit(chat, mid, MENU_TEXT, MENU_KB)
        return
    if cmd == "help":
        edit(chat, mid, HELP, [BACK])
        return
    if cmd == "lessons":
        edit(chat, mid, *lessons_menu())
        return
    if cmd == "L":
        g = lesson_game(int(a[1]))
        LAST[g["i"]] = 0
        edit(chat, mid, game_text(g, "w"), game_kb(g, "w"))
        return
    if cmd == "a":
        nm = "Shaxmat" if a[1] == "c" else "Shashka"
        kb = [[btn("⚪ %s" % LEVEL[l], "go|%s|a|%d|w" % (a[1], l)),
               btn("⚫ %s" % LEVEL[l], "go|%s|a|%d|b" % (a[1], l))] for l in (1, 2, 3)]
        edit(chat, mid, "<b>%s: kompyuter bilan</b>\n\nRang va darajani tanla. ⚪ oq birinchi yuradi." % nm, kb + [BACK])
        return
    if cmd == "f":
        if len(a) == 2:
            text = "<b>Do'st bilan o'yin</b>\n\nQaysi rangda o'ynaysan?"
            kb = [[btn("⚪ Oq", "f|%s|w" % a[1]), btn("⚫ Qora", "f|%s|b" % a[1])],
                  [btn("🎲 Tasodifiy", "f|%s|r" % a[1])], BACK]
        else:
            text, kb = invite(a[1], cq["from"]["id"], a[2])
        if state_from_message(msg):
            send(chat, text, kb)
        else:
            edit(chat, mid, text, kb)
        return
    if cmd == "go":
        g = new_game(a[1], a[2], L=int(a[3]), me=a[4])
        with lock_for(g["i"]):
            ai_turn(g, chat, mid)
        return

    # --- taxta ---
    g = state_from_message(msg)
    if not g:
        return "O'yin topilmadi. /start bosing."
    lk = lock_for(g["i"])
    if not lk.acquire(blocking=False):
        return "Bir soniya, o'ylayapman..."
    try:
        return play(cq, a, g, chat, mid)
    finally:
        lk.release()


def play(cq, a, g, chat, mid):
    cmd = a[0]
    if g["n"] < LAST.get(g["i"], 0):
        return "Taxta yangilandi, qayta bos."
    friend = g["m"] == "f"
    if friend:
        uid = cq["from"]["id"]
        if uid not in (g["p"][0], g["p"][3]):
            return "Bu sening o'yining emas."
        view = "w" if uid == g["p"][0] else "b"
    else:
        view = g["me"]
    if g.get("over"):
        return "Topshiriq bajarilgan." if g["m"] == "t" else "O'yin tugagan."
    myturn = side(g["w"]) == view

    def show(sel=None, note=""):
        edit(chat, mid, game_text(g, view, note), game_kb(g, view, sel))

    if cmd == "resign":
        kb = board_kb(g, view) + [[btn("🏳 Ha, taslim bo'laman", "resignok", "danger"), btn("Yo'q", "x")]]
        edit(chat, mid, game_text(g, view, "Rostdan ham taslim bo'lasanmi?"), kb)
        return
    if cmd == "resignok":
        g["over"] = ["b" if view == "w" else "w", "taslim bo'ldi"]
        g["n"] += 1
        if friend:
            push_friend(g, view, mid)
        else:
            LAST[g["i"]] = g["n"]
            show()
        return
    if friend and cmd == "draw":
        if g.get("do"):
            return "Durang allaqachon taklif qilingan."
        g["do"] = view
        g["n"] += 1
        push_friend(g, view, mid)
        return "Taklif yuborildi"
    if friend and cmd == "drawok":
        if not g.get("do") or g["do"] == view:
            return "Durang taklifi yo'q."
        g["over"] = ["d", "kelishuv bo'yicha"]
        g["n"] += 1
        push_friend(g, view, mid)
        return

    if not myturn:
        if friend:
            return "Hozir raqib navbati."
        ai_turn(g, chat, mid)  # server o'chib qolgan bo'lsa, davom ettiramiz
        return
    if cmd == "x":
        show()
        return
    if cmd == "undo":
        if not g.get("u"):
            return "Qaytaradigan yurish yo'q."
        g["b"], g["c"], g["e"], g["h"] = g["u"]
        g["k"], g["r"], g["w"] = -1, [], int(view == "w")
        for k in ("u", "lm", "lt"):
            g.pop(k, None)
        g["n"] += 1
        LAST[g["i"]] = g["n"]
        show(note="↩️ Yurish qaytarildi")
        return
    if cmd == "hint" and not friend:
        if g["g"] == "c":
            m = ChessAI(6).scores(tup(g), 3)[0][1]
        else:
            m = CheckersAI(5).scores(tup(g), 6)[0][1]
        show(m[0], "💡 Maslahat: " + mv_text(g, m))
        return

    moves = g_moves(g)
    if cmd == "s":
        s = int(a[1])
        if any(m[0] == s for m in moves):
            show(s)
            return
        p = g["b"][s]
        own = p != "." and (p.isupper() if g["g"] == "c" else p in "wW") == bool(g["w"])
        if not own:
            return "Avval o'z donangni tanla."
        if g["g"] == "s" and moves[0][2] >= 0:
            return "Urish majburiy, boshqa toshni tanla."
        if g["g"] == "c" and in_check(tup(g), bool(g["w"])):
            return "Shah! Avval shohni qutqar."
        return "Bu dona hozir yurolmaydi."
    if cmd == "m":
        f, t = int(a[1]), int(a[2])
        opts = [m for m in moves if m[0] == f and m[1] == t]
        if not opts:
            return "Bunday yurib bo'lmaydi."
        m = opts[0]
        if g["g"] == "c" and m[2]:
            if len(a) < 4:
                up = str.upper if g["w"] else str.lower
                kb = board_kb(g, view) + [[btn(GL[up(x)] + "\ufe0e", "m|%d|%d|%s" % (f, t, x)) for x in "qrbn"],
                                          [btn("Bekor qilish", "x")]]
                edit(chat, mid, game_text(g, view, "Piyoda nimaga aylansin?"), kb)
                return
            m = next((o for o in opts if o[2] == a[3]), m)
        if g["m"] == "t":
            if lesson_ok(g, m):
                last = g["T"] + 1 == len(LESSONS)
                g_apply(g, m)
                g["over"] = ["w", "dars"]
                LAST[g["i"]] = g["n"]
                show(note="✅ <b>Barakalla, to'g'ri!</b>" + (
                    "\nBarcha darslarni tugatding! Endi ustoz bilan o'ynab ko'r." if last else " Keyingi darsga o't."))
                return "To'g'ri! 🎉"
            show(note="❌ Bu yurish emas, yana urinib ko'r.")
            return "Yana urinib ko'r"
        note = coach(g, m) if g["m"] == "l" else ""
        if not friend and g["k"] < 0:
            g["u"] = [g["b"], g["c"], g["e"], g["h"]]
        same = g["w"]
        g_apply(g, m)
        if not g.get("over") and g["w"] == same:  # shashkada urishni davom ettirish
            if friend:  # raqib taxtasi hali yangilanmadi, versiya ham o'zgarmaydi
                g["n"] -= 1
            LAST[g["i"]] = g["n"]
            show(g["k"], "Yana urishing kerak!")
            return
        if friend:
            push_friend(g, view, mid)
        else:
            ai_turn(g, chat, mid, note)
        return
    return


def on_update(u):
    try:
        if "message" in u:
            on_message(u["message"])
        elif "callback_query" in u:
            on_callback(u["callback_query"])
        elif "pre_checkout_query" in u:
            economy.pre_checkout(u["pre_checkout_query"])
    except Exception:
        traceback.print_exc()


# ====================================================================
# ISHGA TUSHIRISH
# Render'da webhook, kompyuterda oddiy (polling) rejim o'zi tanlanadi.
# ====================================================================
POOL = ThreadPoolExecutor(8)
SEEN, SEEN_ORDER = set(), []


def submit(u):
    uid = u.get("update_id")
    if uid in SEEN:
        return
    SEEN.add(uid)
    SEEN_ORDER.append(uid)
    if len(SEEN_ORDER) > 2000:
        SEEN.discard(SEEN_ORDER.pop(0))
    POOL.submit(on_update, u)


def secret():
    return hashlib.sha256(("hook:" + TOKEN).encode()).hexdigest()[:40]


STATUS = "Bot ishga tushyapti..."


class Server(ThreadingHTTPServer):
    request_queue_size = 128  # har bir onlayn o'yinchi bitta ulanishni ushlab turadi

    def handle_error(self, request, addr):
        if not isinstance(sys.exc_info()[1], OSError):  # telefon ulanishni uzgan bo'lsa, xato emas
            traceback.print_exc()


class Hook(BaseHTTPRequestHandler):
    timeout = 30

    def _reply(self, code, text, kind="text/plain"):
        body = text.encode()
        self.send_response(code)
        self.send_header("Content-Type", kind + "; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def do_GET(self):
        path = self.path.split("?")[0]
        if path.startswith("/ad/") and TOKEN and hmac.compare_digest(path[4:].encode(), economy.ad_secret().encode()):
            uid = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query).get("uid", [""])[0]
            ok = uid.isdigit() and online.READY and economy.ad_done(int(uid))
            return self._reply(200, "ok" if ok else "hisoblanmadi")
        if path == "/app":
            return self._reply(200, app_page(), "text/html")
        self._reply(200, STATUS)

    do_HEAD = do_GET

    def do_POST(self):
        n = int(self.headers.get("Content-Length") or 0)
        if self.path == "/api" and TOKEN and 0 < n < 60000:
            try:
                q = json.loads(self.rfile.read(n))
                res = online.handle(q) if isinstance(q, dict) else {"err": "Xato so'rov"}
            except ValueError:
                res = {"err": "Xato so'rov"}
            except Exception:
                traceback.print_exc()
                res = {"err": "Serverda xato chiqdi. Yana urinib ko'r."}
            return self._reply(200, json.dumps(res, ensure_ascii=False), "application/json")
        tok = self.headers.get("X-Telegram-Bot-Api-Secret-Token", "")
        if not TOKEN or self.path != "/hook" or n > 2_000_000 or not hmac.compare_digest(tok.encode(), secret().encode()):
            return self._reply(403, "yo'q")
        body = self.rfile.read(n)
        if b'"successful_payment"' in body or b'"refunded_payment"' in body:
            # to'lov bazaga yozilmaguncha "ok" demaymiz: Telegram xabarni qayta yuboradi
            try:
                m = json.loads(body).get("message") or {}
                good = economy.paid(m) if "successful_payment" in m or "refunded_payment" in m else None
            except Exception:
                traceback.print_exc()
                good = False
            if good is not None:
                return self._reply(200 if good else 500, "ok" if good else "qayta yuboring")
        self._reply(200, "ok")
        try:
            submit(json.loads(body))
        except ValueError:
            pass

    def log_message(self, *a):
        pass


def setup():
    global BOT_NAME, MAIN_APP
    if not TOKEN:
        return "XATO: BOT_TOKEN kiritilmagan. Render'da Environment bo'limiga BOT_TOKEN qo'shing."
    me = api("getMe")
    if not me.get("ok"):
        return "XATO: Telegram tokenni qabul qilmadi (%s). BOT_TOKEN'ni tekshiring." % me.get("description")
    BOT_NAME = me["result"]["username"]
    MAIN_APP = bool(me["result"].get("has_main_web_app"))
    api("setMyCommands", commands=[
        {"command": "start", "description": "Bosh menyu"},
        {"command": "darslar", "description": "Shaxmat darslari"},
        {"command": "yordam", "description": "Qoidalar va yordam"},
        {"command": "paysupport", "description": "To'lov bo'yicha yordam"},
        {"command": "terms", "description": "Xarid shartlari"}])
    if BASE:
        api("setChatMenuButton", menu_button={"type": "web_app", "text": "O'ynash", "web_app": {"url": BASE + "/app"}})
    return ""


def main():
    global STATUS
    online.start(sys.modules[__name__])
    signal.signal(signal.SIGTERM, lambda *a: sys.exit(0))  # Render to'xtatganda bazani yozib ulguramiz
    if BASE:
        # Server darhol ochiladi, so'rovlar esa bot tayyor bo'lgach qabul qilinadi
        srv = Server(("0.0.0.0", int(os.environ.get("PORT", "10000"))), Hook)
        err = setup()
        if not err:
            r = api("setWebhook", url=BASE + "/hook", secret_token=secret(),
                    allowed_updates=["message", "callback_query", "pre_checkout_query"])
            if not r.get("ok"):
                err = "XATO: webhook o'rnatilmadi: %s" % r.get("description")
        STATUS = err or "Bot ishlayapti: https://t.me/" + BOT_NAME
        print(STATUS, flush=True)
        try:
            srv.serve_forever()
        finally:
            online.flush()
        return
    err = setup()
    if err:
        sys.exit(err)
    api("deleteWebhook")
    print("Bot ishlayapti: https://t.me/%s (to'xtatish: Ctrl+C)" % BOT_NAME, flush=True)
    off = 0
    while True:
        r = api("getUpdates", offset=off, timeout=50, allowed_updates=["message", "callback_query", "pre_checkout_query"])
        if not r.get("ok"):
            print("Kutyapman:", r.get("description"), flush=True)
            time.sleep(3)
            continue
        for u in r["result"]:
            off = u["update_id"] + 1
            submit(u)


if __name__ == "__main__":
    main()
