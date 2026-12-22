# -*- coding: utf-8 -*-
"""
SINDAR ARENA: yuraklar, kunlik bonus, haftalik mukofot, reklama, VIP, do'kon,
to'lov (Telegram Stars), yutuqlar va admin buyruqlari.

Pul-mukofot qoidasi: har bir berish/yechish online.LOCK ichida bajariladi, o'yinchi
balansi va jurnal (ledger) yozuvi bazaga BITTA tranzaksiyada tushadi.

Muhit o'zgaruvchilari:
  ADMIN_IDS         admin Telegram raqamlari, vergul bilan
  ADSGRAM_BLOCK_ID  AdsGram Reward bloki (bo'lmasa reklama o'chiq turadi)
"""
import copy
import datetime
import json
import os
import random
import secrets
import time

B = O = None  # bot.py va online.py modullari
ADMINS = {int(x) for x in os.environ.get("ADMIN_IDS", "").replace(" ", "").split(",") if x.isdigit()}
AD_BLOCK = os.environ.get("ADSGRAM_BLOCK_ID", "").strip()
TZ = datetime.timezone(datetime.timedelta(hours=5))  # Toshkent: hafta dushanba 00:00 da yangilanadi

# ------------------------------ sozlamalar ------------------------------
# Admin botda /set orqali o'zgartiradi, o'zgarishlar bazada saqlanadi.
DEFAULTS = {
    "daily": [5, 5, 10, 10, 15, 15, 30],   # 7 kunlik kirish mukofoti (yurak)
    "ad_hearts": 5, "ads_per_vip": 5, "ad_limit": 10,
    "box_games": 3, "box_min": 5, "box_max": 25,  # kuniga nechta onlayn o'yindan keyin quti ochiladi
    "win_points": 3, "draw_points": 1, "pair_limit": 3,  # bir juftlikdan kuniga nechta o'yin haftalikka kiradi
    "week_min": 3,                          # mukofot uchun haftada kamida shuncha o'yin
    "week_rewards": [[100, 7], [60, 3], [40, 1], [20, 0], [20, 0], [10, 0], [10, 0], [10, 0], [10, 0], [10, 0]],
}
CFG = copy.deepcopy(DEFAULTS)

# k: turi, h: yurakdagi narx, stars: Telegram Stars narxi, vip: faqat faol VIP uchun (bepul), days: VIP kunlari
ITEMS = {
    "f_silver": {"k": "frame", "n": "Kumush ramka", "h": 40},
    "f_ruby": {"k": "frame", "n": "Yoqut ramka", "h": 80},
    "f_emerald": {"k": "frame", "n": "Zumrad ramka", "h": 80},
    "f_crown": {"k": "frame", "n": "Toj ramka", "vip": 1},
    "f_star": {"k": "frame", "n": "Yulduz ramka", "vip": 1},
    "t_dusk": {"k": "theme", "n": "Shom", "h": 60},
    "t_forest": {"k": "theme", "n": "O'rmon", "h": 60},
    "t_gold": {"k": "theme", "n": "Oltin saroy", "vip": 1},
    "b_marble": {"k": "board", "n": "Marmar taxta", "h": 90},
    "b_emerald": {"k": "board", "n": "Zumrad taxta", "h": 90},
    "b_night": {"k": "board", "n": "Tungi taxta", "h": 120},
    "b_royal": {"k": "board", "n": "Shohona taxta", "vip": 1},
    "p_gold": {"k": "chess", "n": "Oltin va po'lat", "h": 150},
    "p_ruby": {"k": "chess", "n": "Yoqut donalar", "h": 120},
    "p_royal": {"k": "chess", "n": "Shohona donalar", "vip": 1},
    "c_ruby": {"k": "checkers", "n": "Yoqut toshlar", "h": 90},
    "c_emerald": {"k": "checkers", "n": "Zumrad toshlar", "h": 90},
    "c_royal": {"k": "checkers", "n": "Shohona toshlar", "vip": 1},
    "vip7": {"k": "vip", "n": "VIP, 7 kun", "days": 7, "h": 200},
    "vip30": {"k": "vip", "n": "VIP, 30 kun", "days": 30, "stars": 100},
    "vip90": {"k": "vip", "n": "VIP, 90 kun", "days": 90, "stars": 250},
}
KINDS = ("frame", "theme", "board", "chess", "checkers")

MIGRATION = [
    "ALTER TABLE users ADD COLUMN eco TEXT",
    "CREATE TABLE ledger(ref TEXT PRIMARY KEY, uid INTEGER, hearts INTEGER, vip INTEGER, at INTEGER)",
    "CREATE INDEX ledger_u ON ledger(uid, at)",
    "CREATE TABLE weekly(week TEXT, g TEXT, uid INTEGER, pts INTEGER, w INTEGER, n INTEGER, PRIMARY KEY(week, g, uid))",
    "CREATE INDEX weekly_p ON weekly(week, g, pts)",
    "CREATE TABLE weeks_closed(week TEXT PRIMARY KEY, at INTEGER)",
    "CREATE TABLE payments(charge TEXT PRIMARY KEY, uid INTEGER, item TEXT, stars INTEGER, at INTEGER, refunded INTEGER)",
    "CREATE TABLE promos(code TEXT PRIMARY KEY, hearts INTEGER, vip INTEGER, left INTEGER)",
    "CREATE TABLE promo_used(code TEXT, uid INTEGER, at INTEGER, PRIMARY KEY(code, uid))",
    "CREATE TABLE config(k TEXT PRIMARY KEY, v TEXT)",
]


def new_eco():
    return {"h": 0, "vip": 0, "own": [], "eq": {}, "day": "", "streak": 0, "ad": ["", 0], "adv": 0, "adr": 0,
            "box": ["", 0, 0], "wk": ["", {}], "vs": ["", {}], "dnd": 0, "ach": []}


def read_eco(s):
    e = new_eco()
    try:
        e.update(json.loads(s or "{}"))
    except ValueError:
        pass
    return e


def load_config():
    for k, v in O.DB.run([("SELECT k,v FROM config", ())])[0]:
        apply_config(k, json.loads(v))


def apply_config(k, v):
    """Turi noto'g'ri qiymatni rad etadi."""
    num = lambda x: isinstance(x, int) and not isinstance(x, bool) and 0 <= x <= 10 ** 6
    if k.startswith(("price.", "stars.")):
        kind, i = k.split(".", 1)
        f = "h" if kind == "price" else "stars"
        if i not in ITEMS or f not in ITEMS[i] or not num(v) or v < 1:
            raise ValueError
        ITEMS[i][f] = v
        return
    if k not in DEFAULTS:
        raise ValueError
    if k == "daily":
        good = isinstance(v, list) and len(v) == 7 and all(num(x) for x in v)
    elif k == "week_rewards":
        good = isinstance(v, list) and len(v) <= 50 and all(
            isinstance(x, list) and len(x) == 2 and all(num(y) for y in x) for x in v)
    else:
        good = num(v)
    if not good or k in ("ads_per_vip", "box_games") and v < 1:
        raise ValueError
    CFG[k] = v


# ------------------------------ vaqt ------------------------------------
def day(t=None):
    return datetime.datetime.fromtimestamp(t or time.time(), TZ).strftime("%Y-%m-%d")


def week(t=None):
    y, w, _ = datetime.datetime.fromtimestamp(t or time.time(), TZ).isocalendar()
    return "%d-W%02d" % (y, w)


def week_left():
    n = datetime.datetime.now(TZ)
    end = (n + datetime.timedelta(days=7 - n.weekday())).replace(hour=0, minute=0, second=0, microsecond=0)
    return int((end - n).total_seconds())


# ------------------------------ balans ----------------------------------
def is_vip(e):
    return e["vip"] > time.time()


def grant(u, ref, hearts=0, vip=0):
    """LOCK ichida. ref takrorlanmas kalit, jurnalda bir marta yoziladi."""
    e = u.eco
    e["h"] = max(0, e["h"] + hearts)
    if vip:
        e["vip"] = int(max(time.time(), e["vip"]) + vip * 86400) if vip > 0 else max(0, e["vip"] + vip * 86400)
    O.save(("l", ref), "INSERT OR IGNORE INTO ledger(ref,uid,hearts,vip,at) VALUES(?,?,?,?,?)",
           (ref, u.id, hearts, vip, int(time.time())))
    u.save()
    u.bump()


def prize(h, v):
    return " va ".join(x for x in ("%d yurak" % h if h else "", "%d kun VIP" % v if v else "") if x)


def worn(e, k):
    """Kiyilgan buyum. VIP tugagan bo'lsa, VIP buyum ko'rinmaydi."""
    i = e["eq"].get(k, "")
    it = ITEMS.get(i)
    return i if it and (is_vip(e) if it.get("vip") else i in e["own"]) else ""


def deco(e):
    """Boshqalarga ko'rinadigan bezak."""
    return {"vip": is_vip(e), "fr": worn(e, "frame")}


def me(u):
    e = u.eco
    d = day()
    return {"h": e["h"], "vip": e["vip"] if is_vip(e) else 0, "dnd": bool(e["dnd"]),
            "eq": {k: worn(e, k) for k in KINDS}, "gift": e["day"] != d}


# ------------------------------ o'yin tugaganda -------------------------
ACH = {
    "win1": lambda s, u: s["w"] >= 1, "win10": lambda s, u: s["w"] >= 10, "win50": lambda s, u: s["w"] >= 50,
    "games100": lambda s, u: s["w"] + s["l"] + s["d"] >= 100,
    "both": lambda s, u: u.st["c"]["w"] > 0 and u.st["s"]["w"] > 0,
    "r1300": lambda s, u: max(u.st[g]["r"] for g in "cs" if u.st[g]["n"]) >= 1300 if any(
        u.st[g]["n"] for g in "cs") else False,
    "r1500": lambda s, u: max(u.st[g]["r"] for g in "cs" if u.st[g]["n"]) >= 1500 if any(
        u.st[g]["n"] for g in "cs") else False,
    "streak7": lambda s, u: u.eco["streak"] >= 7,
}


def achieve(u, extra=""):
    s = {k: u.st["c"][k] + u.st["s"][k] for k in "wld"}
    new = [a for a, f in ACH.items() if a not in u.eco["ach"] and f(s, u)]
    if extra and extra not in u.eco["ach"]:
        new.append(extra)
    if new:
        u.eco["ach"] += new
        u.tell("Yangi yutuq! Profilingda ko'r")


def played(m, res):
    """LOCK ichida, natijali onlayn o'yindan keyin. users qatorini chaqiruvchi saqlaydi."""
    d, w = day(), week()
    us = {c: m.user(c) for c in "wb"}
    for c, u in us.items():
        e = u.eco
        if e["box"][0] != d:
            e["box"] = [d, 0, 0]
        e["box"][1] += 1
        if m.kind == "r":
            if e["vs"][0] != d:
                e["vs"] = [d, {}]
            opp = str(us["b" if c == "w" else "w"].id)
            k = e["vs"][1][opp] = e["vs"][1].get(opp, 0) + 1
            if k <= CFG["pair_limit"]:
                if e["wk"][0] != w:
                    e["wk"] = [w, {}]
                p = e["wk"][1].setdefault(m.g, [0, 0, 0])
                p[0] += CFG["draw_points"] if res == "d" else CFG["win_points"] if res == c else 0
                p[1] += res == c
                p[2] += 1
                O.save(("w", w, m.g, u.id), "INSERT OR REPLACE INTO weekly(week,g,uid,pts,w,n) VALUES(?,?,?,?,?,?)",
                       (w, m.g, u.id, *p))
        achieve(u)


# ------------------------------ haftalik reyting ------------------------
WEEK_SQL = " FROM weekly x JOIN users u ON u.id=x.uid WHERE x.week=? AND x.g=? "
_closed = set()


def week_top(g):
    rows = O.DB.run([("SELECT u.id,u.name,u.photo,u.%s_r,x.pts,x.w,x.n,u.eco" % g + WEEK_SQL +
                      "ORDER BY x.pts DESC,x.w DESC,x.n,u.id LIMIT 50", (week(), g))])[0]
    return [dict(zip(("id", "name", "photo", "r", "pts", "w", "n"), r), **deco(read_eco(r[7]))) for r in rows]


def week_rank(u, g):
    p = u.eco["wk"][1].get(g) if u.eco["wk"][0] == week() else None
    if not p:
        return None, None
    k = O.DB.run([("SELECT COUNT(*)" + WEEK_SQL + "AND (x.pts>? OR (x.pts=? AND (x.w>? OR (x.w=? AND (x.n<? OR"
                   " (x.n=? AND u.id<?))))))", (week(), g, p[0], p[0], p[1], p[1], p[2], p[2], u.id))])[0][0][0]
    return k + 1, {"pts": p[0], "w": p[1], "n": p[2]}


def close_weeks():
    """Tugagan haftalar mukofotini bir marta tarqatadi. Server dushanba uxlagan bo'lsa, uyg'onganda bajaradi."""
    old = O.DB.run([("SELECT DISTINCT week FROM weekly WHERE week<? AND week NOT IN (SELECT week FROM weeks_closed)",
                     (week(),))])[0]
    for (wk,) in old:
        if wk in _closed or not O._write():  # hisoblashdan oldin hamma natija bazada bo'lishi shart
            continue
        win = []
        for g in "cs":
            rows = O.DB.run([("SELECT x.uid FROM weekly x WHERE x.week=? AND x.g=? AND x.n>=? AND x.pts>0 "
                              "ORDER BY x.pts DESC,x.w DESC,x.n,x.uid LIMIT ?",
                              (wk, g, CFG["week_min"], len(CFG["week_rewards"])))])[0]
            win += [(g, i, O.load(r[0], True)) for i, r in enumerate(rows)]
        with O.LOCK:
            _closed.add(wk)
            for g, i, u in win:
                h, v = CFG["week_rewards"][i]
                grant(u, "week:%s:%s:%d" % (wk, g, i + 1), h, v)
                if i < 3:
                    achieve(u, "top3")
                    u.save()
                text = "Haftalik %s reytingida %d-o'rin! Mukofot: %s" % (O.NAME[g], i + 1, prize(h, v))
                u.tell(text)
                if not u.online():
                    O.notify(u, "🏆 " + text)
            O.save(("wc", wk), "INSERT OR IGNORE INTO weeks_closed(week,at) VALUES(?,?)", (wk, int(time.time())))
        O._top.clear()


# ------------------------------ bonus -----------------------------------
def a_bonus(u, q):
    with O.LOCK:
        e, d = u.eco, day()
        yest = day(time.time() - 86400)
        done = e["day"] == d
        streak = e["streak"] if e["day"] in (d, yest) else 0
        box = e["box"] if e["box"][0] == d else [d, 0, 0]
        return {"daily": {"days": CFG["daily"], "pos": (streak - 1) % 7 + 1 if done else streak % 7, "done": done,
                          "streak": streak},
                "box": {"need": CFG["box_games"], "have": min(box[1], CFG["box_games"]), "open": bool(box[2]),
                        "min": CFG["box_min"], "max": CFG["box_max"]},
                "ad": {"on": bool(AD_BLOCK), "block": AD_BLOCK, "hearts": CFG["ad_hearts"], "limit": CFG["ad_limit"],
                       "today": e["ad"][1] if e["ad"][0] == d else 0, "per": CFG["ads_per_vip"], "have": e["adv"]},
                "h": e["h"], "vip": e["vip"] if is_vip(e) else 0}


def a_daily(u, q):
    e, d = u.eco, day()
    if e["day"] == d:
        return "Bugungi sovg'ani olgansan. Ertaga qaytib kel."
    e["streak"] = e["streak"] + 1 if e["day"] == day(time.time() - 86400) else 1
    e["day"] = d
    h = CFG["daily"][(e["streak"] - 1) % 7]
    achieve(u)
    grant(u, "day:%s:%d" % (d, u.id), h)
    u.tell("+%d yurak" % h)


def a_box(u, q):
    e, d = u.eco, day()
    if e["box"][0] != d or e["box"][1] < CFG["box_games"]:
        return "Quti uchun bugun %d ta onlayn o'yin o'yna." % CFG["box_games"]
    if e["box"][2]:
        return "Bugungi qutini ochgansan."
    e["box"][2] = 1
    h = random.randint(CFG["box_min"], max(CFG["box_min"], CFG["box_max"]))
    grant(u, "box:%s:%d" % (d, u.id), h)
    u.tell("Qutidan %d yurak chiqdi!" % h)


def a_adstart(u, q):
    """Reklama ko'rsatishdan oldin. Mukofot faqat ad_done() da, AdsGram serveri tasdiqlagach beriladi."""
    e, d = u.eco, day()
    if not AD_BLOCK:
        return "Reklama hozircha ulanmagan."
    if e["ad"][0] == d and e["ad"][1] >= CFG["ad_limit"]:
        return "Bugungi reklama chegarasi tugadi."
    e["adr"] = int(time.time())
    u.save()


def ad_secret():
    return B.mac("ads", "reward", 32)


def ad_done(uid):
    """AdsGram Reward URL. Yashirin manzilga keladi; bitta boshlangan ko'rish bir marta hisoblanadi."""
    u = O.load(uid)
    if not u or not AD_BLOCK:
        return False
    with O.LOCK:
        e, d = u.eco, day()
        if e["ad"][0] != d:
            e["ad"] = [d, 0]
        if time.time() - e["adr"] > 900 or e["ad"][1] >= CFG["ad_limit"]:
            return False
        e["adr"] = 0
        e["ad"][1] += 1
        e["adv"] += 1
        v = 1 if e["adv"] >= CFG["ads_per_vip"] else 0
        if v:
            e["adv"] = 0
        grant(u, "ad:%s:%d:%d" % (d, uid, e["ad"][1]), CFG["ad_hearts"], v)
        u.tell("Reklama uchun: +" + prize(CFG["ad_hearts"], v))
    return True


_promo_lock = __import__("threading").Lock()
_tries = {}


def a_promo(u, q):
    code = str(q.get("code") or "").strip().upper()[:30]
    now = time.time()
    t = _tries[u.id] = [x for x in _tries.get(u.id, []) if now - x < 60] + [now]
    if len(t) > 5:
        return {"err": "Juda ko'p urinish. Bir daqiqa kut."}
    if len(_tries) > 5000:
        _tries.clear()
    with _promo_lock:
        if not O._write():
            return {"err": "Server band, birozdan keyin urinib ko'r."}
        row, used = O.DB.run([("SELECT hearts,vip,left FROM promos WHERE code=?", (code,)),
                              ("SELECT 1 FROM promo_used WHERE code=? AND uid=?", (code, u.id))])
        if not row or row[0][2] < 1:
            return {"err": "Bunday kod yo'q yoki u tugagan."}
        if used:
            return {"err": "Bu kodni ishlatib bo'lgansan."}
        h, v, left = row[0]
        with O.LOCK:
            O.save(("pr", code), "UPDATE promos SET left=? WHERE code=?", (left - 1, code))
            O.save(("pu", code, u.id), "INSERT OR IGNORE INTO promo_used(code,uid,at) VALUES(?,?,?)", (code, u.id, int(now)))
            grant(u, "promo:%s:%d" % (code, u.id), h, v)
            u.tell("Kod qabul qilindi: +" + prize(h, v))
        O._write()
        return {"ok": 1}


# ------------------------------ do'kon ----------------------------------
def a_shop(u, q):
    with O.LOCK:
        return {"items": [dict(v, id=k) for k, v in ITEMS.items()], "own": u.eco["own"], "pay": pay_on(),
                "h": u.eco["h"], "vip": u.eco["vip"] if is_vip(u.eco) else 0}


def a_buy(u, q):
    """Yurakka sotib olish. Narx va balans faqat serverda."""
    i = str(q.get("item"))
    it = ITEMS.get(i)
    if not it or "h" not in it:
        return "Bu buyum sotilmaydi."
    if i in u.eco["own"]:
        return "Bu buyum senda bor."
    if u.eco["h"] < it["h"]:
        return "Yurak yetmaydi. Yana %d ta kerak." % (it["h"] - u.eco["h"])
    if it["k"] != "vip":
        u.eco["own"].append(i)
        u.eco["eq"][it["k"]] = i
    grant(u, "buy:%s:%d:%s" % (i, u.id, secrets.token_hex(4)), -it["h"], it.get("days", 0))


def a_equip(u, q):
    k, i = q.get("k"), str(q.get("item") or "")
    if k not in KINDS:
        return "Xato so'rov"
    it = ITEMS.get(i)
    if i:
        if not it or it["k"] != k:
            return "Xato so'rov"
        if it.get("vip") and not is_vip(u.eco):
            return "Bu buyum faqat VIP a'zolar uchun."
        if not it.get("vip") and i not in u.eco["own"]:
            return "Avval sotib ol."
    u.eco["eq"][k] = i
    u.save()
    u.bump()


def a_dnd(u, q):
    u.eco["dnd"] = int(bool(q.get("on")))
    u.save()
    u.bump()


# ------------------------------ Telegram Stars --------------------------
def pay_on():
    """Doimiy baza bo'lmasa pullik savdo yopiq: aks holda xarid server uxlaganda yo'qolardi."""
    return bool(B.BASE and O.DURABLE)


def a_invoice(u, q):
    i = str(q.get("item"))
    it = ITEMS.get(i)
    if not it or "stars" not in it:
        return {"err": "Bu buyum Stars bilan sotilmaydi."}
    if not pay_on():
        return {"err": "To'lov hozircha yoqilmagan."}
    body = "%s:%d:%d" % (i, u.id, it["stars"])
    x = B.api("createInvoiceLink", title="SINDAR ARENA " + it["n"], description="VIP belgi, maxsus ramkalar, "
              "taxta va donalar. O'yinda ustunlik bermaydi.", payload=body + ":" + B.mac("pay", body, 16),
              provider_token="", currency="XTR", prices=[{"label": it["n"], "amount": it["stars"]}])
    return {"link": x["result"]} if x.get("ok") else {"err": "To'lovni ochib bo'lmadi. Keyinroq urinib ko'r."}


def _payload(s):
    try:
        i, uid, stars, sig = s.split(":")
        body = "%s:%s:%s" % (i, uid, stars)
        if i in ITEMS and B.hmac.compare_digest(sig.encode(), B.mac("pay", body, 16).encode()):
            return i, int(uid), int(stars)
    except ValueError:
        pass
    return None


def pre_checkout(pq):
    p = _payload(pq.get("invoice_payload", ""))
    ok = bool(p and O.READY and pay_on() and pq.get("currency") == "XTR" and pq["from"]["id"] == p[1]
              and pq.get("total_amount") == p[2] == ITEMS[p[0]].get("stars"))
    B.api("answerPreCheckoutQuery", pre_checkout_query_id=pq["id"], ok=ok,
          **({} if ok else {"error_message": "Narx o'zgargan yoki to'lov vaqtincha yopiq. Do'konni qayta och."}))


def paid(msg):
    """successful_payment / refunded_payment. True - bazaga yozildi; False - Telegram qayta yuborsin."""
    if not O.READY:
        return False
    s = msg.get("successful_payment")
    if not s:
        return refunded(msg["refunded_payment"].get("telegram_payment_charge_id"))
    p, charge = _payload(s.get("invoice_payload", "")), s["telegram_payment_charge_id"]
    if not p or s.get("currency") != "XTR" or s.get("total_amount") != p[2]:
        print("Noma'lum to'lov:", charge, flush=True)
        return True
    u = O.load(p[1], True)
    with _promo_lock:
        if not O._write():
            return False
        if O.DB.run([("SELECT 1 FROM payments WHERE charge=?", (charge,))])[0]:
            return True
        with O.LOCK:
            O.save(("pay", charge), "INSERT OR IGNORE INTO payments(charge,uid,item,stars,at,refunded) VALUES(?,?,?,?,?,0)",
                   (charge, u.id, p[0], p[2], int(time.time())))
            grant(u, "pay:" + charge, 0, ITEMS[p[0]]["days"])
            u.tell("To'lov qabul qilindi. %s faollashdi!" % ITEMS[p[0]]["n"])
        for _ in range(3):
            if O._write():
                return True
    return False  # Telegram qayta yuboradi; o'shanda charge bo'yicha takror berilmaydi


def refunded(charge):
    with _promo_lock:
        if not O._write():
            return False
        row = O.DB.run([("SELECT uid,item,refunded FROM payments WHERE charge=?", (charge,))])[0]
        if not row or row[0][2]:
            return True
        u = O.load(row[0][0], True)
        with O.LOCK:
            O.save(("rf", charge), "UPDATE payments SET refunded=1 WHERE charge=?", (charge,))
            grant(u, "refund:" + charge, 0, -ITEMS[row[0][1]]["days"])
        return O._write()


# ------------------------------ bot buyruqlari --------------------------
TERMS = ("<b>SINDAR ARENA: xarid shartlari</b>\n\n• VIP va bezaklar raqamli tovar, o'yinda ustunlik bermaydi.\n"
         "• VIP to'lovdan keyin darhol yoqiladi va muddati tugagach o'zi to'xtaydi, avtomatik yechilmaydi.\n"
         "• Yuraklar pulga almashtirilmaydi.\n• Muammo bo'lsa: /paysupport va savolingizni yozing.\n"
         "• Bu bot orqali xaridlar bo'yicha Telegram qo'llab-quvvatlash xizmati yordam bera olmaydi.")


def command(chat, uid, text):
    """Buyruq tanilsa True qaytaradi."""
    a = text.split()
    c = a[0].split("@")[0].lower()
    say = lambda t: B.send(chat, t)
    if c == "/id":
        say("Sening Telegram raqaming: <code>%d</code>" % uid)
    elif c == "/terms":
        say(TERMS)
    elif c in ("/paysupport", "/support"):
        body = text.partition(" ")[2].strip()[:800]
        if not body:
            say("To'lov bo'yicha savolingizni bitta xabarda yozing, masalan:\n<code>/paysupport VIP yoqilmadi</code>")
        elif not ADMINS:
            say("Qo'llab-quvvatlash hali sozlanmagan. Keyinroq urinib ko'ring.")
        else:
            rows = O.DB.run([("SELECT charge,item,stars FROM payments WHERE uid=? ORDER BY at DESC LIMIT 3", (uid,))])[0]
            for x in ADMINS:
                B.send(x, "💬 To'lov savoli, <code>%d</code>:\n%s\n\n%s" % (uid, B.esc(body), "\n".join(
                    "%s, %d Stars: <code>%s</code>" % (r[1], r[2], B.esc(r[0])) for r in rows) or "Xaridlar yo'q"))
            say("Savolingiz yuborildi.")
    elif c in ("/admin", "/set", "/give", "/promo", "/refund") and uid in ADMINS:
        try:
            say(admin(c, a[1:], text))
        except (ValueError, IndexError, KeyError):
            say("Buyruq noto'g'ri. Namuna uchun /admin yuboring.")
    else:
        return False
    return True


def admin(c, a, text):
    if c == "/admin":
        ad = "%s/ad/%s?uid=[userId]" % (B.BASE, ad_secret()) if B.BASE else "server manzili yo'q"
        n = O.DB.run([("SELECT COUNT(*) FROM users", ()), ("SELECT COUNT(*),COALESCE(SUM(stars),0) FROM payments WHERE refunded=0", ())])
        return ("<b>Admin</b>\nO'yinchilar: %d, xaridlar: %d (%d Stars)\nDoimiy baza: %s\nReklama: %s\n\n"
                "AdsGram Reward URL (hech kimga bermang):\n<code>%s</code>\n\n<b>Sozlamalar</b>\n%s\n%s\n\n"
                "<b>Buyruqlar</b>\n/set ad_hearts 5\n/set daily [5,5,10,10,15,15,30]\n/set price.f_ruby 80\n/set stars.vip30 100\n"
                "/give RAQAM yurak vip_kun\n/promo KOD yurak vip_kun nechta_odam\n/refund TO'LOV_KODI") % (
            n[0][0][0], n[1][0][0], n[1][0][1], "bor" if O.DURABLE else "YO'Q", "yoqilgan" if AD_BLOCK else "o'chiq",
            B.esc(ad), B.esc("\n".join("%s = %s" % (k, json.dumps(v)) for k, v in CFG.items())),
            B.esc(", ".join("%s=%s" % (k, v.get("h") or "%d Stars" % v["stars"]) for k, v in ITEMS.items() if not v.get("vip"))))
    if c == "/set":
        k, v = a[0], json.loads(text.split(None, 2)[2])
        apply_config(k, v)
        with O.LOCK:
            O.save(("cf", k), "INSERT OR REPLACE INTO config(k,v) VALUES(?,?)", (k, json.dumps(v)))
        return "✅ %s = %s" % (B.esc(k), B.esc(json.dumps(v)))
    if c == "/give":
        uid, h, v = (int(x) for x in a[:3])
        u = O.load(uid)
        if not u:
            return "Bunday o'yinchi yo'q."
        with O.LOCK:
            grant(u, "give:" + secrets.token_hex(6), h, v)
            if h > 0 or v > 0:
                u.tell("Sovg'a: +" + prize(max(h, 0), max(v, 0)))
        return "✅ Berildi"
    if c == "/promo":
        code, h, v, n = a[0].upper()[:30], int(a[1]), int(a[2]), int(a[3])
        if min(h, v, n) < 0 or not h + v:
            raise ValueError
        with O.LOCK:
            O.save(("pr", code), "INSERT OR REPLACE INTO promos(code,hearts,vip,left) VALUES(?,?,?,?)", (code, h, v, n))
        O._write()
        return "✅ Kod: <code>%s</code>, %s, %d kishiga" % (B.esc(code), prize(h, v), n)
    row = O.DB.run([("SELECT uid,refunded FROM payments WHERE charge=?", (a[0],))])[0]
    if not row or row[0][1]:
        return "Bunday to'lov yo'q yoki u qaytarilgan."
    x = B.api("refundStarPayment", user_id=row[0][0], telegram_payment_charge_id=a[0])
    if not x.get("ok"):
        return "Qaytarib bo'lmadi: " + B.esc(x.get("description"))
    refunded(a[0])
    return "✅ Stars qaytarildi, VIP muddati qisqartirildi"


ACTS = {"daily": a_daily, "box": a_box, "adstart": a_adstart, "buy": a_buy, "equip": a_equip, "dnd": a_dnd}
READS = {"bonus": a_bonus, "shop": a_shop, "promo": a_promo, "invoice": a_invoice}


def start(bot, online):
    global B, O
    B, O = bot, online
