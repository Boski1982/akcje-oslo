# -*- coding: utf-8 -*-
"""Dywidendy+: osobny test z ostatnich 5 lat, co działo się z kursem przed dniem ex i po nim.

Uruchamiany raz dziennie poza zwykłym skanem. Niczego nie zmienia w rankingu: czyta dane/www/dane.json,
a wynik zapisuje do osobnego pliku dane/www/dywidendy.json.

Zasady:
- kurs to zwykłe zamknięcie (Close, skorygowane tylko o podziały akcji), a dywidenda jest dodawana osobno;
- kwota i waluta pochodzą z komunikatu spółki w NewsWeb, Yahoo służy do sprawdzenia. Waluty przelicza kurs Norges Bank;
- gdy źródła się nie zgadzają, wypłata jest pokazana z ostrzeżeniem i nie wchodzi do statystyk;
- trzy stałe strategie, bez dobierania najlepszej dla spółki.
"""
import math
import re
import statistics
import time
import urllib.parse
from bisect import bisect_left, bisect_right
from datetime import date, datetime, timedelta, timezone

import akcje_skaner as a

LAT = 5
STRATEGIE = {"A": (-5, 10), "B": (-10, 20), "C": (0, 20)}  # sesje względem dnia ex: kupno, sprzedaż (kurs zamknięcia)
KOSZT = 0.1              # % za kupno i tyle samo za sprzedaż
MIN_PROBA = 4            # poniżej tylu zdarzeń strona pisze „za mała próba”
PELNA_PROBA = 8          # od tylu zdarzeń wynik testu liczy się w ocenie w pełni
MAKS_ODRABIANIE = 250    # po tylu sesjach spadek uznaje się za nieodrobiony
ZGODNOSC = 0.12          # tyle mogą się różnić kwoty z NewsWeb i Yahoo (inny dzień przeliczenia waluty)
LIMIT_CZASU = 50 * 60    # sekundy na czytanie komunikatów w jednym uruchomieniu, resztę dokończy następne
PAMIEC = "dywidendy_plus.json"
WALUTY = ("USD", "EUR", "SEK", "DKK", "GBP")
WAGI = {"jakosc": 30, "odrabianie": 25, "trend": 20, "stabilnosc": 15, "plynnosc": 10}


# ---------- kalendarz Oslo Børs ----------
def wielkanoc(r):
    x, b, c = r % 19, r // 100, r % 100
    d = (19 * x + b - b // 4 - (b - (b + 8) // 25 + 1) // 3 + 15) % 30
    e = (32 + 2 * (b % 4) + 2 * (c // 4) - d - c % 4) % 7
    m = d + e - 7 * ((x + 11 * d + 22 * e) // 451) + 114
    return date(r, m // 31, m % 31 + 1)


def wolne(r):
    w = wielkanoc(r)
    return {date(r, 1, 1), date(r, 5, 1), date(r, 5, 17), date(r, 12, 24), date(r, 12, 25), date(r, 12, 26), date(r, 12, 31),
            *(w + timedelta(days=n) for n in (-3, -2, 1, 39, 50))}


def sesja(d):
    return d.weekday() < 5 and d not in wolne(d.year)


# ---------- komunikaty z NewsWeb ----------
KONIEC = re.compile(r"This information is (?:published|subject)|This announcement|This stock exchange|Denne (?:opplysningen|informasjonen)|Disclosure regulation|"
                    r"For (?:more|further|additional) information|For mer informasjon|Contact(?:s| person| information)?:|Kontakt", re.I)
LICZBA = r"(?<![\d.,])(\d+(?:[.,]\d+)?)(?![.,]?\d|[ \u00a0]\d{3}\b)"
WAL = r"(NOK|USD|US\$|\$|US dollars?|EUR|SEK|DKK|GBP|Norwegian kroner?|norske kroner|kroner|kr\.?)"
KWOTA = re.compile(rf"{WAL}\s*{LICZBA}|{LICZBA}\s*{WAL}\b", re.I)
KWOTA_POLE = re.compile(r"(?:(?:dividend|distribut\w+|cash) amount(?: per share)?|distributed amount|utbyttebel[øo]p|utbytte per aksje|dividend per share|dividend|amount|bel[øo]p)"
                        r"[^:.]{0,45}:\s*(.{0,70})", re.I)
WALUTA_POLE = re.compile(r"(?:declared|announced|deklarert|annonsert|dividend)?\s*(?:currency|valuta)[^:]{0,12}:\s*(.{0,22})", re.I)
NADZW = r"(?:extra-?ordinary|ekstraordin\w+|special(?: one-time| interim| cash)?)"
NADZW_SLOWO = re.compile(rf"{NADZW}\s+(?:cash |interim |one-time )?(?:dividend|utbytte|distribution|utdeling|portion|component|part)", re.I)
NADZW_KWOTA = re.compile(rf"{NADZW}[^.;:]{{0,60}}?{KWOTA.pattern}|(?:{KWOTA.pattern})\s*(?:per share\s*)?(?:\(?(?:as|in|is|av|som)?\s*(?:an?\s+)?){NADZW}\s+(?:cash )?(?:dividend|utbytte|distribution)", re.I)
# „Ordinary cash dividend amount: 0.35 Extraordinary cash dividend amount: 0.35”: dwie części tej samej wypłaty
DWIE = re.compile(rf"(?<!extra)(?<!extra-)\b(?:ordinary|regular|ordin[æa]rt?)\s+(?:quarterly |cash )*(?:dividend|utbytte)[^:.]{{0,20}}:\s*(?:{WAL}\s*)?{LICZBA}.{{0,60}}?{NADZW}\s+(?:cash )?(?:dividend|utbytte)[^:.]{{0,20}}:\s*(?:{WAL}\s*)?{LICZBA}", re.I)
MILIONY = re.compile(r"\s*(?:million|mill|mn\b|billion|bn\b)", re.I)
DATA_PO = re.compile(r"\s*(?:\.|st|nd|rd|th)?\s*(?:jan|feb|mar|apr|ma[yi]|jun|jul|aug|sep|o[ck]t|nov|de[cs])|-\d|\s*(?:%|per ?cent|prosent)", re.I)
EX_INACZEJ = re.compile(r"\bex[^\w\s]?\s?(?:dividend|distribution|div|utbytte)\.?\s*(date|dato|day|dag)", re.I)  # różne zapisy tego samego pola
KAPITAL = re.compile(r"paid[- ]in[- ](?:share )?capital|innbetalt (?:aksje)?kapital|contributed surplus|return of capital|repayment of (?:share )?capital|"
                     r"share premium|overkurs|capital repayment", re.I)
W_AKCJACH = re.compile(r"distribut\w+ (?:of |in the form of )?(?:the )?[\w.,’' ]{0,60}shares (?:in|of|to)|dividend[- ]in[- ]kind|(?:dividend|distribution) in specie|share distribution|tingsutbytte", re.I)
UPRZYW = re.compile(r"preference share|preferanseaksje|\bPREF\b", re.I)


def waluta(x):
    x = (x or "").lower().strip(" .")
    if not x:
        return None
    if x.startswith(("nok", "norwegian", "norsk", "kr")):
        return "NOK"
    if x.startswith(("us", "$")):
        return "USD"
    return x[:3].upper() if x[:3].upper() in WALUTY else None


def kwota_z(m, od=1):
    """(liczba, waluta) z dopasowania KWOTA; grupy zaczynają się od numeru `od`."""
    g = m.groups()[od - 1:od + 3]
    return (float((g[1] or g[2]).replace(",", ".")), waluta(g[0] or g[3])) if g[1] or g[2] else (None, None)


def rozbierz(tytul, tresc):
    """Wypłaty z jednego komunikatu: dzień ex, wypłata, kwota, waluta, część nadzwyczajna i czy to zwrot kapitału.
    Dodatkowa dywidenda („additional”, „supplementary”) to w Oslo zwykła druga rata, więc nie liczy się jako nadzwyczajna."""
    t = " ".join((tresc or "").split())
    k = KONIEC.search(t, 200)
    t = t[:k.start()] if k else t
    t = EX_INACZEJ.sub(r"ex-\1", t)
    calosc, wynik = tytul + ". " + t, []
    terminy = a.terminy_dywidendy(t)
    m = [y for y in a.DYW_EX.finditer(t) if a.daty_z(t[y.end():y.end() + 60])]
    odcinki = [t[m[i - 1].end() if i else 0:y.start()] for i, y in enumerate(m)]  # tekst należący do każdej z kilku wypłat
    for nr, x in enumerate(terminy):
        czesc = f"{tytul}. {odcinki[nr]}" if len(terminy) > 1 and len(odcinki) == len(terminy) else calosc
        ile = wal = None
        dwie = DWIE.search(t)
        if dwie:
            ile = round(float(dwie[2].replace(",", ".")) + float(dwie[4].replace(",", ".")), 6)
            wal = waluta(dwie[1] or dwie[3])
        elif len(terminy) > 1 and x["kwota"]:  # kilka rat w jednym komunikacie, każda ma swoją kwotę
            ile, wal = x["kwota"], x["waluta"]
        for m in KWOTA_POLE.finditer(t) if ile is None else ():
            pole = m[1]
            q = next((q for q in KWOTA.finditer(pole) if not MILIONY.match(pole, q.end())), None)
            g = re.match(rf"\W*{LICZBA}", pole)
            if q:
                ile, wal = kwota_z(q)
            elif g and not MILIONY.match(pole, g.end()) and not DATA_PO.match(pole, g.end()):
                ile = float(g[1].replace(",", "."))
            if ile:
                break
        if ile is None and x["kwota"]:
            ile, wal = x["kwota"], x["waluta"]
        if ile is None:  # „dividend of NOK 1.50 per share” w zwykłym zdaniu
            for q in KWOTA.finditer(calosc):
                if re.match(r"\s*(?:per|pr\.?)\s+(?:common |ordinary )?(?:share|aksje)", calosc[q.end():], re.I):
                    ile, wal = kwota_z(q)
                    break
        if ile and not wal:
            w = WALUTA_POLE.search(t)
            wal = waluta(w[1]) if w else None
            if wal is None and w:
                wal = next((waluta(z) for z in re.findall(WAL, w[1], re.I)), None)
        nadz = None
        if dwie:
            nadz = float(dwie[4].replace(",", "."))
        elif NADZW_SLOWO.search(czesc) or NADZW_KWOTA.search(czesc):
            nadz = ile
            for m in NADZW_KWOTA.finditer(czesc):
                kw, _ = kwota_z(m, 1)
                if kw is None:
                    kw, _ = kwota_z(m, 5)
                if kw and ile and kw < ile * 0.999:
                    nadz = kw
                    break
        wynik.append({"ex": x["ex"], "wyplata": x["wyplata"], "kwota": ile, "waluta": wal, "nadz": nadz, "kapital": bool(KAPITAL.search(calosc)),
                      "akcje": bool(W_AKCJACH.search(calosc)), "uprzyw": bool(UPRZYW.search(calosc))})
    razem = {}
    for x in wynik:  # zwykła i nadzwyczajna z tym samym dniem ex, podane osobno, to jedna wypłata z dwóch części
        y = razem.get(x["ex"])
        if y and y["kwota"] and x["kwota"] and y["waluta"] == x["waluta"] and (y["nadz"] is None) != (x["nadz"] is None):
            y["nadz"] = y["nadz"] if x["nadz"] is None else x["nadz"]
            y["kwota"] = round(y["kwota"] + x["kwota"], 6)
        elif not y:
            razem[x["ex"]] = x
    return list(razem.values())


def komunikaty(dzis):
    """{symbol: {dzień ex: wypłata}} z 5 lat. Treść przeczytanych komunikatów jest w pamięci, więc każdy czyta się tylko raz."""
    pam, lista, start = a.wczytaj(PAMIEC, {}), {}, time.monotonic()
    d = date(dzis.year - LAT, dzis.month, 1) - timedelta(days=60)
    while d <= dzis:
        k = min(d + timedelta(days=150), dzis)
        for fraza in ("key information", "nøkkelinformasjon"):
            q = urllib.parse.urlencode({"category": "", "issuer": "", "fromDate": d, "toDate": k, "market": "", "messageTitle": fraza}, quote_via=urllib.parse.quote)
            x = a.pobierz_json(f"{a.NEWSWEB}/v1/newsreader/list?{q}")["data"]
            if x.get("overflow"):
                print(f"Uwaga: lista komunikatów {d}–{k} jest niepełna")
            for m in x["messages"]:
                if not m.get("test") and not m.get("correctedByMessageId") and a.DYW_TYTUL.search(m["title"]):
                    lista[str(m["messageId"])] = m
        d = k + timedelta(days=1)
    # ten sam komunikat po norwesku i angielsku: wystarczy angielski
    ang = {(m["issuerSign"].strip(), m["publishedTime"][:10]) for m in lista.values() if re.search("key info", m["title"], re.I)}
    potrzebne = {i: m for i, m in lista.items() if re.search("key info", m["title"], re.I) or (m["issuerSign"].strip(), m["publishedTime"][:10]) not in ang}
    nowe = {i: pam[i] for i in potrzebne if i in pam}
    for i in sorted((i for i in potrzebne if i not in pam), key=int, reverse=True):
        if time.monotonic() - start > LIMIT_CZASU:
            break
        m = potrzebne[i]
        try:
            t = " ".join((a.pobierz_json(f"{a.NEWSWEB}/v1/newsreader/message?messageId={i}")["data"]["message"].get("body") or "").split())
        except Exception as ex:
            print(f"Uwaga: komunikat {i}: {type(ex).__name__}")
            continue
        k = KONIEC.search(t, 200)
        nowe[i] = [m["issuerSign"].strip(), m["publishedTime"][:10], m["title"], (t[:k.start()] if k else t)[:2600]]
    a.zapisz(a.DANE / PAMIEC, nowe)
    wynik = {}
    for i, (sym, dnia, tytul, tresc) in sorted(nowe.items(), key=lambda y: (y[1][1], int(y[0]))):
        for w in rozbierz(tytul, tresc):
            bylo = wynik.setdefault(sym, {}).get(w["ex"])
            if bylo:  # późniejszy komunikat poprawia wcześniejszy, ale nie gubi tego, co tamten wiedział
                for p in ("kwota", "waluta", "wyplata"):
                    w[p] = w[p] if w[p] is not None else bylo[p]
                w["nadz"] = w["nadz"] if w["nadz"] is not None else bylo["nadz"]
                w["kapital"] = w["kapital"] or bylo["kapital"]
            wynik[sym][w["ex"]] = {**w, "id": i, "ogl": min(dnia, bylo["ogl"]) if bylo else dnia}
    print(f"Komunikaty o dywidendach: {len(nowe)} z {len(potrzebne)}, spółki: {len(wynik)}", flush=True)
    return wynik, {"jest": len(nowe), "razem": len(potrzebne)}


# ---------- waluty i kursy ----------
def norges_bank(od):
    """{waluta: ([dni], [kursy w NOK])}. Kurs z danego dnia albo ostatni wcześniejszy."""
    url = f"https://data.norges-bank.no/api/data/EXR/B.{'+'.join(WALUTY)}.NOK.SP?" + urllib.parse.urlencode({"format": "csv", "startPeriod": od, "locale": "en"})
    a.sprawdz_zgode(url)
    w = [x.split(";") for x in a.pobierz(url).lstrip("\ufeff").replace('"', "").strip().splitlines()]
    g = {n: i for i, n in enumerate(w[0])}
    wynik = {}
    for x in w[1:]:
        if x[g["OBS_VALUE"]]:
            wynik.setdefault(x[g["BASE_CUR"]], []).append((x[g["TIME_PERIOD"]], float(x[g["OBS_VALUE"]]) / 10 ** int(x[g["UNIT_MULT"]])))
    granice = {"USD": (5, 20), "EUR": (6, 20), "SEK": (0.5, 2), "DKK": (0.8, 3), "GBP": (7, 25)}
    for k, p in wynik.items():
        p.sort()
        if not all(granice[k][0] < v < granice[k][1] for _, v in p):
            raise RuntimeError(f"nieprawdopodobny kurs {k}")
    return {k: ([d for d, _ in p], [v for _, v in p]) for k, p in wynik.items()}


def kurs_nb(nb, wal, dzien):
    if wal == "NOK":
        return 1.0
    dni, v = nb.get(wal, ([], []))
    i = bisect_right(dni, dzien) - 1
    return v[i] if i >= 0 else None


def historia(symbole, od):
    import yfinance as yf
    wynik = {}
    for i in range(0, len(symbole), 50):
        partia = [s + ".OL" for s in symbole[i:i + 50]]
        df = yf.download(partia, start=str(od), actions=True, auto_adjust=False, group_by="ticker", progress=False, threads=4, timeout=30)
        for t in partia:
            if t in df.columns.get_level_values(0):
                h = df[t].dropna(subset=["Close"])
                h = h[h["Close"] > 0]
                if len(h):
                    wynik[t[:-3]] = h
        time.sleep(a.PRZERWA)
    return wynik


def waluty_yahoo(symbole):
    """{symbol: {dzień: waluta}} dla dywidend, przy których Yahoo podaje walutę. Brak wpisu znaczy, że nie podaje."""
    import yfinance as yf
    wynik, porazki = {}, 0
    for s in symbole:
        try:
            d = yf.Ticker(s + ".OL").get_dividends(period="10y")
            if hasattr(d, "columns") and "currency" in d.columns:
                wynik[s] = {str(i.date()): x for i, x in d["currency"].items() if x}
            porazki = 0
        except Exception:
            porazki += 1
            if porazki >= 8:
                print("Uwaga: Yahoo nie podaje walut dywidend, zostaje porównanie z NewsWeb")
                break
        time.sleep(a.PRZERWA / 3)
    return wynik


# ---------- łączenie źródeł ----------
def blisko(x, y):
    return bool(x and y) and abs(x / y - 1) <= ZGODNOSC


def polacz(yahoo, wal_y, nw, podzialy, nb, wal_raportu, kurs_przed, od, dzis):
    """Jedna lista wypłat ze źródeł. yahoo: [(dzień, kwota)], nw: {dzień ex: wypłata}. Zwraca wypłaty z kwotą w NOK i uwagą, gdy coś się nie zgadza."""
    wynik, uzyte = [], set()
    do_podzialu = lambda ex: math.prod(v for d, v in podzialy if d > ex)  # Yahoo cofa dywidendy o podziały akcji, a komunikat nie
    znane = {x["waluta"] for x in nw.values() if x["waluta"]}
    tryby = []  # w jakiej walucie Yahoo podaje dywidendy tej spółki, sprawdzone na wypłatach z komunikatem
    pary = []
    for d, kw in yahoo:
        kand = sorted((abs((date.fromisoformat(e) - date.fromisoformat(d)).days), e) for e in nw if e not in uzyte)
        e = kand[0][1] if kand and kand[0][0] <= 4 else None
        if e:
            uzyte.add(e)
        pary.append((d, kw, e))
        x = nw.get(e) if e else None
        if x and x["kwota"] and x["waluta"] and x["waluta"] != "NOK":
            f, k = kurs_nb(nb, x["waluta"], e), x["kwota"] / do_podzialu(e)
            if f:
                tryby.append("oryginał" if blisko(kw, k) else "NOK" if blisko(kw, k * f) else "?")
    tryb = max(set(tryby), key=tryby.count) if tryby else None
    for d, kw, e in pary + [(None, None, e) for e in nw if e not in uzyte]:
        x, ex, uw = nw.get(e) if e else None, e or d, None
        if ex < od or x and x["uprzyw"] and kw is None:
            continue
        w = {"ex": ex, "wyplata": x["wyplata"] if x else None, "id": x["id"] if x else None, "ogl": x["ogl"] if x else None, "kapital": bool(x and x["kapital"]),
             "kwota": None, "waluta": None, "nok": None, "nadz": None, "zrodlo": "NewsWeb i Yahoo" if x and kw else "NewsWeb" if x else "Yahoo", "uwaga": None}
        ny = None  # kwota z Yahoo w koronach
        wy = (wal_y or {}).get(d) if d else None
        if kw:
            if wy:
                f = kurs_nb(nb, wy, ex)
                ny = kw * f if f else None
            elif not x or not x["waluta"]:
                if znane <= {"NOK"} and (znane or wal_raportu in (None, "NOK")) or tryb == "NOK":
                    ny = kw
                elif tryb == "oryginał":
                    wy = max(znane - {"NOK"}, key=lambda z: sum(v["waluta"] == z for v in nw.values()))
                    ny = kw * (kurs_nb(nb, wy, ex) or 0) or None
                else:
                    uw = "waluta dywidendy niepewna"
        if x and x["kwota"] and x["waluta"]:
            k, f = x["kwota"] / do_podzialu(ex), kurs_nb(nb, x["waluta"], min(ex, str(dzis)))
            w["kwota"], w["waluta"] = round(k, 5), x["waluta"]
            if f:
                w["nok"] = k * f
                if x["nadz"]:
                    w["nadz"] = min(1.0, x["nadz"] / x["kwota"])
            if kw and f and not (blisko(kw, k) or blisko(kw, k * f) or blisko(ny, k * f)):
                uw = f"NewsWeb podaje {k:.4g} {x['waluta']}, a Yahoo {kw:.4g} {wy or ''}".strip()
        elif ny:
            w["kwota"], w["waluta"], w["nok"] = round(kw, 5), wy or "NOK", ny
            w["nadz"] = 1.0 if x and x["nadz"] is not None else None
        elif x and x["akcje"]:
            uw = "wypłata w akcjach innej spółki"
        elif not uw:
            uw = "brak kwoty na akcję"
        if kw and not w["kwota"]:
            w["kwota"] = round(kw, 5)
        p = kurs_przed(ex)
        w["stopa"] = 100 * w["nok"] / p if w["nok"] and p else None
        if w["stopa"] and w["stopa"] > 30 and w["zrodlo"] != "NewsWeb i Yahoo" and not uw:
            uw = "nieprawdopodobnie wysoka kwota, sprawdź komunikat"
        w["uwaga"] = uw
        if uw:
            w["nok_niepewne"] = True
        wynik.append(w)
    wynik.sort(key=lambda y: y["ex"])
    # bez komunikatu nie wiadomo, czy wypłata była nadzwyczajna, więc mocno odstająca kwota dostaje ostrzeżenie
    for w in wynik:
        if w["nadz"] is None and w["zrodlo"] == "Yahoo" and w["stopa"]:
            inne = [y["stopa"] for y in wynik if y is not w and y["stopa"] and not y["nadz"] and not y["uwaga"]]
            if len(inne) >= 3 and w["stopa"] > 3 * statistics.median(inne) and w["stopa"] > 4:
                w["nadz"], w["przypuszczenie"] = 1.0, True
    return wynik


def typ(w):
    n, k = w["nadz"] or 0, " (zwrot kapitału)" if w["kapital"] else ""
    if w.get("przypuszczenie"):
        return "możliwa nadzwyczajna"
    return "nadzwyczajna" + k if n > 0.95 else "regularna + nadzwyczajna" + k if n else "zwrot kapitału" if k else "regularna"


# ---------- test ----------
def zbadaj(z, sr200, obx, i, dyw, poprz, nast):
    """Kursy wokół dnia ex (i to numer sesji) i trzy strategie. Zwraca None w miejscach, dla których nie ma jeszcze kursu."""
    n = len(z)
    k = lambda j: z[j] if 0 <= j < n and z[j] else None
    r = {"k": [a.liczba(k(i + p)) for p in (-10, -5, -1, 0, 5, 10, 20)], "spadek": None, "dni": None, "trwa": None, "s": {}}
    przed, wdniu = k(i - 1), k(i)
    if przed and wdniu:
        r["spadek"] = round(100 * (przed - wdniu) / dyw)
        for j in range(i, min(n, i + MAKS_ODRABIANIE + 1)):
            if z[j] and z[j] >= przed - 1e-9:
                r["dni"] = j - i
                break
        else:
            r["trwa"] = min(n - 1 - i, MAKS_ODRABIANIE)
    c = KOSZT / 100
    for nazwa, (we, wy) in STRATEGIE.items():
        p, q, skrot = i + we, i + wy, False
        if nast is not None and q >= nast:  # wyjście najpóźniej dzień przed kolejnym dniem ex
            q, skrot = nast - 1, True
        if poprz is not None and p < poprz:
            p, skrot = poprz, True
        kp, ks = k(p), k(q)
        if not kp or not ks or q <= p or not obx[p] or not obx[q]:
            continue
        dy = dyw if p < i <= q else 0
        r["s"][nazwa] = [round(100 * (ks * (1 - c) / (kp * (1 + c)) - 1), 3), round(100 * dy / (kp * (1 + c)), 3), round(100 * (obx[q] / obx[p] - 1), 3),
                         None if not sr200[p] else int(kp > sr200[p]), int(skrot), p]
    return r


def statystyka(zd, nazwa, podatek=0.0, tylko_trend=True):
    """Te same wzory są na stronie. Wynik po kosztach, z dywidendą po podatku; zwrot kapitału nie jest opodatkowany jako dywidenda."""
    w = []
    for e in zd:
        x = e["s"].get(nazwa) if e.get("licz") else None
        if x and (not tylko_trend or x[3] == 1):
            r = x[0] + x[1] * (1 - (0 if e["kap"] else podatek))
            w.append((r, r - x[2]))
    if not w:
        return {"n": 0}
    r = [x for x, _ in w]
    return {"n": len(w), "srednia": statistics.mean(r), "mediana": statistics.median(r), "wygrane": 100 * sum(x > 0 for x in r) / len(r),
            "najgorszy": min(r), "obx": statistics.median(x for _, x in w)}


# ---------- ocena ----------
sk = a.sk


def polowa(x):
    return 0.5 if x is None else x


def oceniaj(d, f):
    """0-100. Nieznany wskaźnik liczy się jako połowa punktów, tak jak w głównym rankingu, i jest wypisany w brakach."""
    c = {}
    if f["bank"]:
        c["Zysk pokrywa dywidendę"] = (22, sk(d["pok_z"], 0.8, 1.8))
    else:
        c["Zysk pokrywa dywidendę"] = (10, sk(d["pok_z"], 0.8, 1.8))
        c["Wolna gotówka pokrywa"] = (8, sk(d["pok_f"], 0.8, 1.5))
        c["Dług netto / EBITDA"] = (6, sk(f["dlug"], 4, 1))
    c["Bez cięć dywidendy"] = (8 if f["bank"] else 6, None if d["ciecia"] is None else max(0.0, 1 - len(d["ciecia"]) / 2))
    jakosc = sum(w * polowa(v) for w, v in c.values())
    odr = [e for e in d["zd"] if e.get("licz") and (e["dni"] is not None or (e["trwa"] or 0) >= 20)]
    szybko = sk(sum(e["dni"] is not None and e["dni"] <= 20 for e in odr) / len(odr), 0.2, 0.9) if odr else None
    st = [statystyka(d["zd"], n) for n in STRATEGIE]
    st = [x for x in st if x["n"]]
    ponad, proba = (statistics.mean(x["obx"] for x in st), statistics.mean(x["n"] for x in st)) if st else (None, 0)
    waga = lambda n: min(1.0, n / PELNA_PROBA)
    odrabianie = 10 * (szybko or 0) * waga(len(odr)) + 15 * (sk(ponad, -1, 4) or 0) * waga(proba)
    t = [(6, sk(d["sr200"], -5, 10)), (4, sk(d["sr50"], -5, 5)), (3, sk(d["m"][1], -10, 15)), (4, sk(d["m"][2], -10, 25)), (3, sk(d["m"][3], -10, 40))]
    trend = sum(w * polowa(v) for w, v in t)
    y = d["stopa12"]
    poziom = 0.0 if not y else sk(y, 0, 4) if y <= 4 else 1.0 if y <= 8 else a.skala(y, 14, 8)
    stab = 8 * poziom + 7 * polowa(d["rowno"])
    plyn = 10 * (sk(math.log10(f["obrot"]), 5, 7) if f["obrot"] else 0)
    d["cz"] = {k: round(v, 1) for k, v in {"jakosc": jakosc, "odrabianie": odrabianie, "trend": trend, "stabilnosc": stab, "plynnosc": plyn}.items()}
    d["braki"] = [k for k, (_, v) in c.items() if v is None]
    return round(sum(d["cz"].values()))


def lata_wyplat(zd, od, dzis):
    """Regularne wypłaty z pełnych lat, w walucie spółki, żeby kurs korony nie udawał cięcia. Zwraca {rok: suma}, albo None przy niepewnych danych."""
    reg = [e for e in zd if e["nok"] and (e["nadz"] or 0) <= 0.95 and not e["ost"]]
    if not reg:
        return None
    wal = {e["wal"] for e in reg}
    kw = (lambda e: e["kw"]) if len(wal) == 1 else (lambda e: e["nok"])
    pierwszy = max(dzis.year - LAT + 1, date.fromisoformat(od).year + (0 if od[5:] <= "01-10" else 1))
    ostatni = dzis.year if (dzis.month, dzis.day) >= (12, 28) else dzis.year - 1
    zle = {int(e["ex"][:4]) for e in zd if e["ost"]}
    return {r: sum(kw(e) * (1 - (e["nadz"] or 0)) for e in reg if int(e["ex"][:4]) == r) for r in range(pierwszy, ostatni + 1) if r not in zle}


def spolka(s, d, h, sesje, nr, obx, nw, wal_y, nb, wal_raportu, dzis):
    """Wszystko o jednej spółce albo None, gdy przez 5 lat nie zapłaciła dywidendy i żadnej nie ogłosiła."""
    od5 = str(date(dzis.year - LAT, dzis.month, min(dzis.day, 28)))
    c = {str(i.date()): float(v) for i, v in h["Close"].items()}
    z, ost, wiek = [], None, 0
    for x in sesje:  # dni bez transakcji: ostatni znany kurs, ale najwyżej z 10 sesji
        if x in c:
            ost, wiek = c[x], 0
        else:
            wiek += 1
        z.append(ost if wiek <= 10 else None)
    suma, ile, sr200 = 0.0, 0, []
    for i, v in enumerate(z):
        suma, ile = suma + (v or 0), ile + bool(v)
        if i >= 200:
            suma, ile = suma - (z[i - 200] or 0), ile - bool(z[i - 200])
        sr200.append(suma / 200 if ile == 200 else None)
    nr_ex = lambda x: bisect_left(sesje, x)
    kurs_przed = lambda ex: next((z[j] for j in range(min(nr_ex(ex), len(z)) - 1, -1, -1) if z[j]), None)
    kol = lambda k: [(str(i.date()), float(v)) for i, v in h[k].items() if v and v > 0] if k in h else []
    w = polacz(kol("Dividends"), wal_y, nw, kol("Stock Splits"), nb, wal_raportu, kurs_przed, od5, dzis)
    if not w:
        return None
    zd, indeksy = [], [nr_ex(e["ex"]) for e in w]
    for j, e in enumerate(w):
        i = indeksy[j]
        x = {"ex": e["ex"], "wy": e["wyplata"], "ogl": e["ogl"], "kw": e["kwota"], "wal": e["waluta"], "nok": a.liczba(e["nok"]), "nadz": a.liczba(e["nadz"], 3) or None, "kap": e["kapital"],
             "typ": typ(e), "st": a.liczba(e["stopa"], 2), "zr": e["zrodlo"], "ost": e["uwaga"], "id": e["id"], "k": None, "spadek": None, "dni": None, "trwa": None, "s": {}}
        # do statystyk: pewna kwota, regularna wypłata, dzień ex już był
        x["licz"] = bool(e["nok"] and not e["uwaga"] and (e["nadz"] or 0) <= 0.95 and i < len(sesje))
        if e["nok"] and not e["uwaga"] and i < len(sesje) and i > 0:
            x.update(zbadaj(z, sr200, obx, i, e["nok"], max((q for q in indeksy if q < i), default=None), min((q for q in indeksy if q > i), default=None)))
            for v in x["s"].values():  # czy w dniu zakupu dzień ex był już ogłoszony w NewsWeb; bez komunikatu nie wiadomo
                v[5] = None if not e["ogl"] else int(e["ogl"] <= sesje[v[5]])
        zd.append(x)
    n, teraz = len(z), next((v for v in reversed(z) if v), None)
    if not teraz:
        return None
    zm = lambda k: a.liczba((teraz / z[n - 1 - k] - 1) * 100, 1) if n > k and z[n - 1 - k] else None
    o50 = [v for v in z[-50:] if v]
    rok = str(dzis - timedelta(days=365))
    reg12 = sum(e["nok"] * (1 - (e["nadz"] or 0)) for e in zd if e["nok"] and not e["ost"] and rok < e["ex"] <= str(dzis))
    stopa12 = 100 * reg12 / teraz
    pok_z = 0.0 if d.get("strata") else 100 / d["pe"] / stopa12 if d.get("pe") and stopa12 else 100 / d["wyplata"] if d.get("wyplata") else None
    pok_f = None if d.get("finanse") or d.get("fcf") is None or not stopa12 else max(0.0, d["fcf"] / stopa12)
    lata = lata_wyplat(zd, sesje[0] if h.index[0].date() <= date.fromisoformat(sesje[0]) + timedelta(days=20) else str(h.index[0].date()), dzis)
    ciecia = None
    if lata and len(lata) >= 2:
        r = sorted(lata)
        ciecia = [b for x, b in zip(r, r[1:]) if b == x + 1 and lata[x] > 0 and lata[b] < 0.9 * lata[x]]
    rowno = None
    if lata and len(lata) >= 2 and any(lata.values()):
        v = list(lata.values())
        rowno = sum(x > 0 for x in v) / len(v) * (1 - min(1.0, statistics.pstdev(v) / statistics.mean(v)))
    regularne = [e["st"] * (1 - (e["nadz"] or 0)) for e in zd if e["st"] and not e["ost"] and (e["nadz"] or 0) <= 0.95 and e["ex"] <= str(dzis)]
    wynik = {"zd": zd, "m": [zm(21), zm(63), zm(126), zm(252)], "sr50": a.liczba((teraz / statistics.mean(o50) - 1) * 100, 1) if len(o50) >= 45 else None,
             "sr200": a.liczba((teraz / sr200[-1] - 1) * 100, 1) if sr200[-1] else None, "stopa12": a.liczba(stopa12, 2), "pok_z": a.liczba(pok_z, 2), "pok_f": a.liczba(pok_f, 2),
             "ciecia": ciecia, "lata": {str(k): a.liczba(v) for k, v in lata.items()} if lata else None, "rowno": a.liczba(rowno, 3),
             "srednia": a.liczba(statistics.mean(regularne), 2) if regularne else None, "ost30": [a.liczba(v) for v in z[-45:]],
             "kroi": any(e["dni"] is None and e["trwa"] for e in zd)}
    wynik["ocena"] = oceniaj(wynik, {"bank": bool(d.get("finanse")), "dlug": d.get("dlug"), "obrot": d.get("obrot")})
    return wynik


def main():
    raport, dzis = a.wczytaj("www/dane.json", None), datetime.now().date()
    if not raport:
        raise SystemExit("Nie ma danych ze skanu, najpierw uruchom skan akcji")
    sp = {d["sym"]: d for d in raport["spolki"]}
    od = date(dzis.year - LAT - 1, dzis.month, 1) - timedelta(days=20)  # rok zapasu na średnią z 200 dni
    nw, stan = komunikaty(dzis)
    nb = norges_bank(od)
    if set(WALUTY) - set(nb):
        raise SystemExit(f"Norges Bank nie podał kursów: {set(WALUTY) - set(nb)}")
    hist = historia([*sorted(sp), "OBX"], od)
    if len(hist) < len(sp) / 2 or "OBX" not in hist:
        raise SystemExit(f"Yahoo zwróciło tylko {len(hist)} spółek, poprzedni wynik zostaje")
    try:
        print(f"Ostatnia sesja dopisana z notowań: {a.dopisz_ostatnia(hist, a.lista_yahoo())} spółek")
    except Exception as ex:
        print(f"Uwaga: lista notowań: {type(ex).__name__}")
    # dni sesyjne: te, w których handlowano wieloma spółkami
    licznik = {}
    for s, h in hist.items():
        for i in h.index[h["Volume"] > 0]:
            licznik[str(i.date())] = licznik.get(str(i.date()), 0) + 1
    prog = max(5, len(hist) * 0.15)
    sesje = sorted(x for x, n in licznik.items() if n >= prog and x <= str(dzis))
    nieznane = [x for x in sesje if not sesja(date.fromisoformat(x))]
    if nieznane:
        print("Uwaga: sesje w dniach uznanych za wolne:", ", ".join(nieznane[-5:]))
    indeks = hist["OBX"]["Close"]
    try:  # pojedyncze zapytanie ma też ostatni dzień, którego nad ranem brakuje w zbiorczym
        import yfinance as yf
        x = yf.Ticker("OBX.OL").history(start=str(od), auto_adjust=False)["Close"].dropna()
        indeks = x if len(x) >= len(indeks) else indeks
    except Exception as ex:
        print(f"Uwaga: OBX: {type(ex).__name__}")
    o, ost, obx = {str(i.date()): float(v) for i, v in indeks.items()}, None, []
    for x in sesje:
        ost = o.get(x, ost)
        obx.append(ost)
    platnicy = sorted(s for s in sp if s in hist and "Dividends" in hist[s] and (hist[s]["Dividends"] > 0).any())
    wal_y = waluty_yahoo(platnicy)
    pam = a.wczytaj("fundamenty.json", {})
    wynik, bledy = {}, []
    for s in sorted(sp):
        if s not in hist:
            continue
        try:
            x = spolka(s, sp[s], hist[s], sesje, None, obx, nw.get(s, {}), wal_y.get(s), nb, (pam.get(s) or {}).get("waluta"), dzis)
            if x:
                wynik[s] = x
        except Exception as ex:
            bledy.append(f"{s}: {type(ex).__name__}: {ex}")
    if len(wynik) < 30:
        raise SystemExit(f"Tylko {len(wynik)} spółek z dywidendą, poprzedni wynik zostaje. {bledy[:3]}")
    przyszle, d = [], date.fromisoformat(sesje[-1]) + timedelta(days=1)
    while len(przyszle) < 110:
        if sesja(d):
            przyszle.append(str(d))
        d += timedelta(days=1)
    a.zapisz(a.WWW / "dywidendy.json", {"czas": datetime.now(timezone.utc).isoformat(), "od": str(date(dzis.year - LAT, dzis.month, min(dzis.day, 28))), "ostatnia": sesje[-1],
                                        "sesje": sesje[-45:] + przyszle, "ile": len(sesje[-45:]), "koszt": KOSZT, "min": MIN_PROBA, "wagi": WAGI, "okna": STRATEGIE, "komunikaty": stan, "bledy": bledy,
                                        "spolki": wynik})
    zd = [e for x in wynik.values() for e in x["zd"]]
    print(f"Gotowe: {len(wynik)} spółek, {len(zd)} wypłat, do statystyk {sum(e['licz'] for e in zd)}, z ostrzeżeniem {sum(bool(e['ost']) for e in zd)}, "
          f"nadzwyczajne {sum((e['nadz'] or 0) > 0.95 for e in zd)}, zwrot kapitału {sum(e['kap'] for e in zd)}, błędy {len(bledy)}")
    zr = {}
    for e in zd:
        zr[e["zr"]] = zr.get(e["zr"], 0) + 1
    print("Źródła wypłat:", zr, "| waluta podana przez Yahoo:", len(wal_y), "spółek")
    for b in bledy[:10]:
        print("Uwaga:", b[:200])


if __name__ == "__main__":
    main()
