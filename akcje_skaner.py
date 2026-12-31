# -*- coding: utf-8 -*-
"""Skaner całego rynku Oslo (Oslo Børs, Expand, Growth). Działa lokalnie, bez AI i bez limitów Claude.

Źródła: Yahoo Finance (kursy, wskaźniki, analitycy), NewsWeb (insiderzy, emisje), Finanstilsynet (krótkie pozycje),
TekInvestor (ruch na forum, tylko informacyjnie).
Wynik: www/dane.json, który pokazuje www/index.html. To filtr do dalszej analizy, nie porada inwestycyjna.
"""
import html as html_lib
import json
import math
import os
import re
import shutil
import sqlite3
import statistics
import time
import urllib.error
import urllib.parse
import urllib.request
import urllib.robotparser
from datetime import datetime, timedelta, timezone
from html.parser import HTMLParser
from pathlib import Path
from zoneinfo import ZoneInfo

import rynek

# ====== USTAWIENIA: tu możesz zmieniać ======
WAGI = {"jakosc": 35, "wycena": 30, "trend": 20, "dywidenda": 15}  # cele analityków są tylko informacją w oknie spółki
# Metody liczone w tle, tylko do porównania w Statystykach. Nie zmieniają oceny na stronie.
WARIANTY = {"z_analitykami": {"jakosc": 25, "wycena": 25, "trend": 20, "dywidenda": 15, "cel": 10, "rewizja": 5},
            "bez_trendu": {"jakosc": 35, "wycena": 30, "dywidenda": 15}}
MIN_SPOLEK, MIN_WSKAZNIKOW = 85, 75  # % poprzedniego skanu; poniżej tego strona zostaje bez zmian
STARY_RAPORT = 300       # po tylu dniach od końca okresu dane finansowe dostają ostrzeżenie
WAGI_STARE = {"cel": 30, "wycena": 25, "dywidenda": 20, "trend": 25}  # poprzedni system, tylko do porównania
MIN_DANYCH = 60          # poniżej tylu % danych spółka nie dostaje oceny
MIN_ANALITYKOW = 3
LIMIT_NIEPEWNY = 60      # najwyższa ocena, gdy co najmniej 2 sygnały mówią, że zysk jest niepewny (1 sygnał: -5 pkt)
WERSJA_OCENY = 6         # zwiększ po każdej zmianie zasad oceny; test rankingu pokazuje, którą wersję mierzy
KOSZT = 0.3              # zakładany koszt jednej transakcji w % (prowizja i spread), tylko do testu rankingu
DUZO_AKCJI = 15          # % przyrostu liczby akcji w rok, od którego przy ujemnej gotówce działa limit oceny
MIN_ZAPAS = 12           # ostrzeżenie, gdy gotówki starczy na mniej miesięcy
# Yahoo wpisuje te spółki do budownictwa albo nie zna ich branży, a to flota offshore
BRANZE = {"DOFG": "Oil & Gas Equipment & Services", "AHTS": "Oil & Gas Equipment & Services", "CDLR": "Marine Shipping"}
MIN_OBROT = 1_000_000    # kr dziennie; poniżej: "mała płynność"
DNI_INSIDER = 30
DNI_EMISJE = 45
STRON_FORUM = 6
PRZERWA = 1.5            # sekundy między zapytaniami, nie zmniejszaj
# ============================================

TU = Path(__file__).resolve().parent
DANE = Path(os.environ.get("SKANER_DANE") or TU / "dane")
WWW = DANE / "www"
NEWSWEB = "https://api3.oslo.oslobors.no"
FORUM = "https://tekinvestor.no"
SHORTY = "https://ssr.finanstilsynet.no/api/v2/instruments"
UA = "AkcjeSkaner/3.0 (prywatny, raz dziennie)"
SUROWCE = [  # symbol Yahoo, nazwa, jednostka, grupa, kategoria spółek, której dotyczy
    ("BZ=F", "Ropa Brent", "USD za baryłkę", "Surowce", "Ropa i gaz"),
    ("TTF=F", "Gaz w Europie (TTF)", "EUR za MWh", "Surowce", "Ropa i gaz"),
    ("ALI=F", "Aluminium", "USD za tonę", "Surowce", "Surowce i chemia"),
    ("HG=F", "Miedź", "USD za funt", "Surowce", "Surowce i chemia"),
    ("GC=F", "Złoto", "USD za uncję", "Surowce", "Surowce i chemia"),
    ("SI=F", "Srebro", "USD za uncję", "Surowce", "Surowce i chemia"),
    ("OBX.OL", "Indeks OBX", "pkt", "Giełda w Oslo", None),
    ("BDRY", "Masowce (fundusz BDRY)", "USD", "Fracht", "Statki"),
    ("BWET", "Tankowce (fundusz BWET)", "USD", "Fracht", "Statki"),
]
# „Surowiec słabnie”: cena niższa od średniej z roku o tyle procent. Fundusze frachtowe wahają się mocniej, więc mają wyższy próg.
SLABNIE = {"BZ=F": 10, "LOSOS": 10, "BWET": 20, "BDRY": 20}
LOSOS_SPOLKI = {"AFISH", "ANDF", "AUSS", "BAKKA", "GIGA", "GSF", "ISLAX", "KLDVK", "LSG", "MAS", "MOWI", "SALM", "SALME"}
TANKOWCE = {"FRO", "OET", "HUNT", "CAPT", "VLCC"}  # ropa surowa; bez chemikaliowców, produktowców i flot mieszanych
MASOWCE = {"HSHP", "CTUS", "JIN"}
SSB = "https://data.ssb.no/api/v0/no/table/03024"  # eksport łososia, dane tygodniowe
PRAD = "https://www.hvakosterstrommen.no"
STREFY = {"NO2": "Prąd, południe (NO2)", "NO5": "Prąd, zachód (NO5)", "NO4": "Prąd, północ (NO4)"}
PRAD_NA_RAZ = 30         # ile brakujących dni na strefę pobrać w jednym skanie
# Spółki zarejestrowane w Szwecji: insiderzy zgłaszają transakcje do szwedzkiego urzędu, a nie zawsze do NewsWeb.
# Dane są otwarte: https://fi.se/en/about-fi/about-fi.se/open-data/
FI = "https://marknadssok.fi.se/Publiceringsklient/en-GB/Search/Search"
SZWECJA = {"PUBLI": "PPI Public Property", "CONTX": "ContextVision", "AKOBO": "Akobo", "INIFY": "Inify"}  # symbol: nazwa w rejestrze
KODY = {"XOSL": "Oslo Børs", "XOAS": "Expand", "MERK": "Growth"}
_robots = {}


def pobierz(url, tresc=None):
    req = urllib.request.Request(url, headers={"User-Agent": UA}, data=None if tresc is None else json.dumps(tresc).encode("utf-8"))
    with urllib.request.urlopen(req, timeout=25) as r:
        return r.read().decode("utf-8")


def sprawdz_zgode(url):
    """Czy robots.txt danego serwisu pozwala czytać ten adres. Zawsze z przerwą między zapytaniami."""
    baza = "{0.scheme}://{0.netloc}".format(urllib.parse.urlsplit(url))
    if baza not in _robots:
        r = urllib.robotparser.RobotFileParser()
        try:
            r.parse(pobierz(baza + "/robots.txt").splitlines())
        except urllib.error.HTTPError as ex:
            if ex.code not in (404, 410):
                raise
            r.parse([])
        _robots[baza] = r
    if not _robots[baza].can_fetch(UA, url):
        raise RuntimeError("serwis nie pozwala na automatyczne czytanie")
    time.sleep(PRZERWA)


def pobierz_json(url, tresc=None):
    sprawdz_zgode(url)
    return json.loads(pobierz(url, tresc))


def wczytaj(nazwa, domyslne):
    try:
        return json.loads((DANE / nazwa).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return domyslne


def zapisz(sciezka, dane):
    tmp = sciezka.with_suffix(".tmp")
    tmp.write_text(json.dumps(dane, ensure_ascii=False, allow_nan=False), encoding="utf-8")
    tmp.replace(sciezka)


def liczba(x, miejsca=4):
    try:
        x = float(x)
        return round(x, miejsca) if math.isfinite(x) else None
    except (TypeError, ValueError):
        return None


# ---------- Yahoo ----------
def lista_yahoo():
    import yfinance as yf
    wynik, start = {}, 0
    while start < 2000:
        r = yf.screen(yf.EquityQuery("eq", ["exchange", "OSL"]), offset=start, size=250,
                      sortField="intradaymarketcap", sortAsc=False)
        partia = r.get("quotes") or []
        for q in partia:
            if q.get("symbol", "").endswith(".OL"):
                wynik[q["symbol"][:-3]] = q
        start += 250
        if len(partia) < 250:
            break
        time.sleep(PRZERWA)
    return wynik


def lista_z_zapasem(bledy):
    """Trzy próby. Gdy Yahoo milczy, nazwy i daty raportów pochodzą z ostatniej udanej listy (do 14 dni), bez starych kwot."""
    zapas, dzis, blad = wczytaj("yahoo.json", {}), datetime.now().date(), None
    for proba in range(3):
        if proba:
            time.sleep(PRZERWA * 20 * proba)
        try:
            lista = lista_yahoo()
            if len(lista) < 100:
                raise RuntimeError(f"tylko {len(lista)} spółek na liście")
            pola = ("longName", "shortName", "earningsTimestampStart", "earningsTimestamp")
            zapisz(DANE / "yahoo.json", {"kiedy": str(dzis), "spolki": {s: {k: q[k] for k in pola if q.get(k)} for s, q in lista.items()}})
            return lista
        except Exception as ex:
            blad = ex
    if zapas.get("kiedy", "") >= str(dzis - timedelta(days=14)):
        bledy.append(f"Lista Yahoo nie odpowiada ({type(blad).__name__}). Nazwy i daty raportów są z {zapas['kiedy']}")
        return zapas["spolki"]
    bledy.append(f"Lista Yahoo nie odpowiada ({type(blad).__name__}). Zamiast nazw są symbole, brakuje dat raportów")
    return {}


def historia_kursow(symbole):
    import yfinance as yf
    wynik = {}
    for i in range(0, len(symbole), 50):
        partia = [s + ".OL" for s in symbole[i:i + 50]]
        df = yf.download(partia, period="2y", actions=True, auto_adjust=False, group_by="ticker",
                         progress=False, threads=4)
        for t in partia:
            if t in df.columns.get_level_values(0):
                d = df[t].dropna(subset=["Close"])
                d = d[d["Close"] > 0]
                if len(d):
                    wynik[t[:-3]] = d
        time.sleep(PRZERWA)
    return wynik


def dopisz_ostatnia(hist, yahoo):
    """Nad ranem Yahoo gubi w historii wczorajszą sesję, choć zna jej kurs w notowaniach. Wtedy ten dzień jest dopisywany. Zwraca liczbę spółek."""
    import pandas as pd
    n = 0
    for s, h in hist.items():
        q = yahoo.get(s) or {}
        kurs, czas = liczba(q.get("regularMarketPrice"), 6), q.get("regularMarketTime")
        if not kurs or kurs <= 0 or not czas or q.get("currency", "NOK") != "NOK":
            continue
        dzien = datetime.fromtimestamp(czas, ZoneInfo("Europe/Oslo")).date()
        if not 0 < (dzien - h.index[-1].date()).days <= 7:
            continue
        w = h.iloc[[-1]].copy()
        w.index = pd.DatetimeIndex([pd.Timestamp(dzien, tz=h.index.tz)])
        for k in w.columns:
            w[k] = float(kurs) if k in ("Open", "High", "Low", "Close", "Adj Close") else float(q.get("regularMarketVolume") or 0) if k == "Volume" else 0.0
        hist[s] = pd.concat([h, w])
        n += 1
    return n


def kursy_minutowe(symbole, pelna):
    """Kursy z ostatnich 5 sesji do wykresu: ostatnia co pół godziny, wcześniejsze co godzinę, każda z kursem zamknięcia. Nie wpływa na ocenę."""
    import yfinance as yf
    czasy, wynik = set(), {}
    for i in range(0, len(symbole), 50):
        partia = [s + ".OL" for s in symbole[i:i + 50]]
        df = yf.download(partia, period="5d", interval="30m", auto_adjust=False, group_by="ticker", progress=False, threads=4, timeout=20)
        for t in partia:
            if t not in df.columns.get_level_values(0):
                continue
            s, z = t[:-3], df[t]["Close"].dropna()
            z = z[z > 0]
            if not len(z):
                continue
            z.index = z.index.tz_convert("Europe/Oslo") + timedelta(minutes=30)  # kurs z końca półgodziny
            zamk = {str(d.date()): float(v) for d, v in pelna[s]["Close"].tail(8).items()}
            ostatni, p = str(z.index[-1].date()), {}
            for d, v in z.items():
                dzien = str(d.date())
                if d.strftime("%H:%M") < "16:25" and (dzien == ostatni or d.minute == 0):
                    p[d.strftime("%Y-%m-%d %H:%M")] = liczba(float(v))
            for dzien in {str(d.date()) for d in z.index}:
                if dzien in zamk and (dzien < str(datetime.now().date()) or datetime.now().hour >= 17):
                    p[dzien + " 16:25"] = liczba(zamk[dzien])
            wynik[s] = p
            czasy |= set(p)
        time.sleep(PRZERWA)
    czasy = sorted(czasy)
    nr = {c: i for i, c in enumerate(czasy)}
    return {"t": czasy, "k": {s: [[nr[c], p[c]] for c in sorted(p)] for s, p in wynik.items()}}


def dodaj_wyplaty(raport):
    """Dywidendy na akcję z tego roku i czterech poprzednich, według Yahoo. Tylko informacja w oknie spółki, nie zmienia oceny."""
    import yfinance as yf
    dzis, sp = datetime.now().date(), {d["sym"]: d for d in raport["spolki"]}
    symbole, n = sorted(sp), 0
    for i in range(0, len(symbole), 50):
        partia = [s + ".OL" for s in symbole[i:i + 50]]
        df = yf.download(partia, start=f"{dzis.year - 4}-01-01", actions=True, auto_adjust=False, group_by="ticker",
                         progress=False, threads=4, timeout=20)
        for t in partia:
            if t not in df.columns.get_level_values(0):
                continue
            h = df[t].dropna(subset=["Close"])
            if len(h) and "Dividends" in h:
                w = h["Dividends"]
                sp[t[:-3]]["wyplaty"] = {"od": str(h.index[0].date()), "l": [[str(d.date()), round(float(v), 4)] for d, v in w[w > 0].items()]}
                n += 1
        time.sleep(PRZERWA)
    if n < len(symbole) / 2:
        raise RuntimeError(f"tylko {n} spółek")
    raport["wyplaty_dzien"] = str(dzis)
    return n


def rsi(zamk, n=14):
    if len(zamk) < n * 3:
        return None
    zm = zamk.diff().dropna()
    wzr = zm.clip(lower=0).ewm(alpha=1 / n, adjust=False).mean().iloc[-1]
    spa = (-zm.clip(upper=0)).ewm(alpha=1 / n, adjust=False).mean().iloc[-1]
    return 100.0 if spa == 0 else liczba(100 - 100 / (1 + wzr / spa), 1)


def z_historii(h):
    z = h["Close"]
    k = float(z.iloc[-1])

    def zmiana(n):
        return liczba((k / float(z.iloc[-1 - n]) - 1) * 100, 2) if len(z) > n else None
    ob = (h["Close"] * h["Volume"]).tail(20)
    return {
        "kurs": liczba(k), "data": str(z.index[-1].date()), "d1": zmiana(1), "m1": zmiana(21), "m6": zmiana(126),
        "sr200": liczba((k / float(z.tail(200).mean()) - 1) * 100, 2) if len(z) >= 200 else None,
        "rsi": rsi(z), "obrot": liczba(ob.median(), 0),
        "dyw": liczba(float(h["Dividends"].sum()) / k * 100, 2) if "Dividends" in h else None,
        "wykres": [[str(d.date()), liczba(v)] for d, v in z.iloc[::-max(1, len(z) // 120)][::-1].items()],
    }


def rytm_dywidendy(h, dzis):
    """Jak często spółka płaci. Liczone z dni odcięcia dywidendy z ostatnich dwóch lat, bez zgadywania przy nierównych odstępach."""
    if "Dividends" not in h:
        return None
    dni = []
    for d in h.index[h["Dividends"] > 0]:
        if not dni or (d.date() - dni[-1]).days >= 12:  # zwykła i dodatkowa wypłata w tym samym tygodniu to jedna
            dni.append(d.date())
    if not dni:
        return {"rodzaj": "nie płaci", "ile": 0, "ostatnia": None}
    odst = [(b - a).days for a, b in zip(dni, dni[1:]) if (dzis - b).days <= 400]
    pasuje = lambda lo, hi: sum(lo <= x <= hi for x in odst) >= 0.7 * len(odst)
    wiek, rodzaj = (dzis - dni[-1]).days, None
    if len(odst) >= 4 and pasuje(20, 45):
        rodzaj = "miesięczna"
    elif len(odst) >= 2 and pasuje(55, 125) and statistics.median(odst) <= 112:
        rodzaj = "kwartalna"
    elif len(odst) >= 2 and pasuje(90, 275) and abs(sum(odst[-2:]) - 365) <= 60 or len(odst) == 1 and 150 <= odst[0] <= 215:
        rodzaj = "półroczna"
    elif len(odst) == 1 and 300 <= odst[0] <= 430:
        rodzaj = "roczna"
    przerwa = {"miesięczna": 75, "kwartalna": 200, "półroczna": 330}.get(rodzaj, 460)
    if wiek > przerwa:
        rodzaj = "wstrzymana"
    return {"rodzaj": rodzaj or ("jedna wypłata" if len(dni) == 1 else "nieregularna"), "ile": sum((dzis - d).days <= 365 for d in dni), "ostatnia": str(dni[-1])}


RDZENIE = {s.rstrip("O") for s in rynek.WSZYSTKIE}


POTWIERDZONE = set()  # nowe symbole potwierdzone komunikatem giełdy, więc na pewno nie są drugim notowaniem


def zbedny(s):
    """Obligacje (BNB95-PRO) i drugie notowania tych samych spółek (DNBO obok DNB, stare HUGOO)."""
    return s not in rynek.WSZYSTKIE | POTWIERDZONE and ("-" in s or s == "HUGOO" or (s.endswith("O") and s.rstrip("O") in RDZENIE))


INDEKS = {}


def surowce(bledy):
    """Kursy surowców, walut i indeksu. Czego Yahoo nie poda, tego strona nie pokazuje."""
    import yfinance as yf
    wynik = []
    for sym, nazwa, jednostka, grupa, kategoria in SUROWCE:
        try:
            surowe = yf.Ticker(sym).history(period="1y", auto_adjust=False).dropna(subset=["Close"])
            h, z = z_historii(surowe), surowe["Close"]
            if sym == "OBX.OL":
                INDEKS["obx"] = surowe  # do porównania w teście rankingu
            wynik.append({"sym": sym, "nazwa": nazwa, "jednostka": jednostka, "grupa": grupa, "kategoria": kategoria,
                          "wobec_roku": liczba((float(z.tail(5).mean()) / float(z.mean()) - 1) * 100, 1) if len(z) >= 200 else None,
                          "szczyt": liczba((float(z.iloc[-1]) / float(z.max()) - 1) * 100, 1) if len(z) >= 200 else None,
                          **{k: h[k] for k in ("kurs", "data", "d1", "m1", "m6", "wykres")}})
        except Exception:
            bledy.append(f"Brak kursu: {nazwa}")
        time.sleep(PRZERWA / 2)
    return wynik


def zmiana_szeregu(p, wstecz):
    """Zmiana w %; brak wyniku, gdy brakuje dawnej wartości albo była zerowa lub ujemna."""
    dawna = p[-1 - wstecz][1] if len(p) > wstecz else None
    return liczba((p[-1][1] / dawna - 1) * 100, 2) if dawna and dawna > 0 else None


def od_szczytu(p, minimum):
    """Ile % poniżej najwyższej wartości z ostatniego roku. Przy krótszej historii brak wyniku."""
    v = [x for _, x in p if x is not None]
    return liczba((v[-1] / max(v) - 1) * 100, 1) if len(v) >= minimum and max(v) > 0 else None


NORGES_BANK = "https://data.norges-bank.no/api/data/EXR/B.{}.NOK.SP"  # otwarte dane banku centralnego, dni robocze


def waluty_nb(bledy):
    """Oficjalne kursy banku centralnego. Złoty jest odwrócony: ile złotych za jedną koronę."""
    return [w for x in (("USD", "USDNOK", "Dolar", "NOK", (5, 20)), ("EUR", "EURNOK", "Euro", "NOK", (6, 20)), ("PLN", "NOKPLN", "Korona w złotych", "zł za 1 NOK", (0.2, 0.8))) for w in kurs_nb(*x, bledy)]


def kurs_nb(kod, sym, nazwa, jednostka, zakres, bledy):
    try:
        url = NORGES_BANK.format(kod) + "?" + urllib.parse.urlencode({"format": "csv", "lastNObservations": 260, "locale": "en"})
        sprawdz_zgode(url)
        wiersze = [w.split(";") for w in pobierz(url).lstrip("\ufeff").replace('"', "").strip().splitlines()]
        mnoznik = wiersze[0].index("UNIT_MULT")
        p = sorted([w[-2], round(10 ** int(w[mnoznik]) / float(w[-1]) if kod == "PLN" else float(w[-1]) / 10 ** int(w[mnoznik]), 5)] for w in wiersze[1:] if re.fullmatch(r"\d{4}-\d\d-\d\d", w[-2]) and float(w[-1]) > 0)
        if not p or p[-1][0] < str(datetime.now().date() - timedelta(days=14)):
            raise RuntimeError("brak świeżego kursu")
        if not zakres[0] < p[-1][1] < zakres[1]:
            raise RuntimeError(f"nieprawdopodobny kurs {p[-1][1]}")
        return [{"sym": sym, "nazwa": nazwa, "jednostka": jednostka, "grupa": "Waluty", "kategoria": None, "kurs": p[-1][1], "data": p[-1][0],
                 "d1": zmiana_szeregu(p, 1), "m1": zmiana_szeregu(p, 21), "m6": zmiana_szeregu(p, 126), "wobec_roku": None, "szczyt": od_szczytu(p, 200),
                 "wykres": p[::-max(1, len(p) // 120)][::-1]}]
    except Exception as ex:
        bledy.append(f"Norges Bank ({nazwa}): {type(ex).__name__}: {ex}")
        return []


def stopy(bledy):
    """Stopa banku centralnego i oprocentowanie obligacji skarbowych. Zmiany są w punktach procentowych."""
    wynik = []
    for klucz, sym, nazwa in (("IR/B.KPRA.SD.R", "STOPA", "Stopa Norges Bank"), ("GOVT_GENERIC_RATES/B.10Y.GBON", "OBL10", "Obligacje Norwegii 10 lat"), ("GOVT_GENERIC_RATES/B.3Y.GBON", "OBL3", "Obligacje Norwegii 3 lata")):
        try:
            url = f"https://data.norges-bank.no/api/data/{klucz}?" + urllib.parse.urlencode({"format": "csv", "lastNObservations": 260, "locale": "en"})
            sprawdz_zgode(url)
            wiersze = [w.split(";") for w in pobierz(url).lstrip("\ufeff").replace('"', "").strip().splitlines()]
            kd, kw = wiersze[0].index("TIME_PERIOD"), wiersze[0].index("OBS_VALUE")
            p = sorted([w[kd], float(w[kw])] for w in wiersze[1:] if w[kw])
            if not p or p[-1][0] < str(datetime.now().date() - timedelta(days=21)) or not -2 < p[-1][1] < 20:
                raise RuntimeError("brak świeżej lub poprawnej wartości")
            roznica = lambda n: liczba(p[-1][1] - p[-1 - n][1], 2) if len(p) > n else None
            zmiana = next((a[0] for b, a in reversed(list(zip(p, p[1:]))) if a[1] != b[1]), None) if sym == "STOPA" else None
            wynik.append({"sym": sym, "nazwa": nazwa, "jednostka": "%", "grupa": "Stopy procentowe", "kategoria": None, "kurs": p[-1][1], "data": p[-1][0], "pp": True,
                          "od": zmiana, "d1": roznica(1), "m1": roznica(21), "m6": roznica(126), "wobec_roku": None, "szczyt": None, "wykres": p[::-max(1, len(p) // 120)][::-1]})
        except Exception as ex:
            bledy.append(f"Norges Bank ({nazwa}): {type(ex).__name__}: {ex}")
    return wynik


def losos_rok_do_roku(p):
    """Ostatnie 4 tygodnie na tle tych samych tygodni rok wcześniej, bo cena łososia zależy od pory roku."""
    teraz, dawniej = [v for _, v in p[-4:]], [v for _, v in p[-56:-52]]
    if len(p) < 54 or None in teraz or not [v for v in dawniej if v]:
        return None
    return liczba((statistics.mean(teraz) / statistics.mean(v for v in dawniej if v) - 1) * 100, 1)


def surowiec_spolki(s, branza):
    """Symbol surowca, od którego najmocniej zależy zysk spółki. Tylko oczywiste przypadki."""
    if s in LOSOS_SPOLKI:
        return "LOSOS"
    if s in TANKOWCE or s in MASOWCE:
        return "BWET" if s in TANKOWCE else "BDRY"
    return "BZ=F" if branza in ("Oil & Gas E&P", "Oil & Gas Integrated") else None


def losos(bledy):
    """Średnia cena eksportowa świeżego łososia z hodowli, tydzień po tygodniu (SSB, tabela 03024)."""
    pytanie = {"query": [{"code": "VareGrupper2", "selection": {"filter": "item", "values": ["01"]}},
                         {"code": "ContentsCode", "selection": {"filter": "item", "values": ["Kilopris"]}},
                         {"code": "Tid", "selection": {"filter": "top", "values": ["57"]}}], "response": {"format": "json-stat2"}}
    try:
        r = pobierz_json(SSB, pytanie)
        tygodnie = sorted(r["dimension"]["Tid"]["category"]["index"].items(), key=lambda x: x[1])
        p = [[t.replace("U", ", tydzień "), liczba(v, 2) if v else None] for (t, _), v in zip(tygodnie, r["value"])]
        while p[-1][1] is None:
            p.pop()
        rok, tydz = p[-1][0].split(", tydzień ")
        if (datetime.now().date() - datetime.fromisocalendar(int(rok), int(tydz), 7).date()).days > 28:
            bledy.append(f"SSB: ostatnia cena łososia jest dopiero z tygodnia {tydz}/{rok}")
        return [{"sym": "LOSOS", "nazwa": "Łosoś, cena eksportowa", "jednostka": "kr za kg", "grupa": "Surowce", "kategoria": "Ryby i łosoś",
                 "kurs": p[-1][1], "data": p[-1][0], "d1": None, "m1": zmiana_szeregu(p, 4), "m6": zmiana_szeregu(p, 26), "wobec_roku": losos_rok_do_roku(p), "szczyt": od_szczytu(p[-53:], 50),
                 "wykres": [x for x in p if x[1] is not None]}]
    except Exception as ex:
        bledy.append(f"SSB (cena łososia): {ex}")
        return []


def prad(bledy):
    """Cena prądu bez VAT, średnia z 7 dni. Brakujące dni historii uzupełnia po trochu w kolejnych skanach."""
    pam, dzis, wynik = wczytaj("prad.json", {}), datetime.now().date(), []
    for strefa, nazwa in STREFY.items():
        dni, porazki = pam.setdefault(strefa, {}), 0
        brak = [d for d in (dzis - timedelta(days=i) for i in range(373)) if str(d) not in dni][:PRAD_NA_RAZ]
        for d in brak:
            try:
                g = [x["NOK_per_kWh"] for x in pobierz_json(f"{PRAD}/api/v1/prices/{d:%Y}/{d:%m-%d}_{strefa}.json")]
                dni[str(d)] = round(100 * statistics.mean(g), 2)
            except Exception as ex:
                porazki += 1
                if porazki >= 3:
                    bledy.append(f"Ceny prądu {strefa}: {ex}")
                    break
        for d in [d for d in dni if d < str(dzis - timedelta(days=380))]:
            del dni[d]
        serie, p, d = [], [], dzis - timedelta(days=372)
        while d <= dzis:
            okno = [dni.get(str(d - timedelta(days=i))) for i in range(7)]
            if None not in okno:
                p.append([str(d), round(statistics.mean(okno), 1)])
            elif p:
                serie.append(p)
                p = []  # luka w danych: szereg zaczyna się od nowa, bez zgadywania
            d += timedelta(days=1)
        p = p or (serie[-1] if serie else [])
        if p and p[-1][0] >= str(dzis - timedelta(days=3)):
            wynik.append({"sym": "PRAD_" + strefa, "nazwa": nazwa, "jednostka": "øre za kWh, średnia 7 dni", "grupa": "Prąd w Norwegii",
                          "kategoria": "Prąd i zielona energia", "kurs": p[-1][1], "data": p[-1][0], "d1": zmiana_szeregu(p, 1),
                          "m1": zmiana_szeregu(p, 30), "m6": zmiana_szeregu(p, 182), "szczyt": od_szczytu(p[-366:], 330), "wykres": p[::-max(1, len(p) // 120)][::-1]})
    zapisz(DANE / "prad.json", pam)
    return wynik


def pilnuj_danych(nowe, stare, dzis):
    """Gdy Yahoo gubi liczbę, przez 7 dni zostaje poprzednia. Nagła zmiana sprzedaży o ponad 5 razy jest zapamiętana jako podejrzana na 14 dni."""
    brak = {}
    for k in ("przychody", "ebitda", "cfo", "fcf", "gotowka", "dlug", "zysk", "roe"):
        if nowe.get(k) is None and stare.get(k) is not None:
            od = (stare.get("brak_od") or {}).get(k, str(dzis))
            if od >= str(dzis - timedelta(days=7)):
                nowe[k], brak[k] = stare[k], od
    a, b = stare.get("przychody"), nowe.get("przychody")
    podejrzane = str(dzis) if a and b and stare.get("waluta") == nowe.get("waluta") and not 0.2 <= b / a <= 5 else stare.get("podejrzane")
    nowe["brak_od"], nowe["podejrzane"] = brak, podejrzane if podejrzane and podejrzane >= str(dzis - timedelta(days=14)) else None


def pasuje_liczba_akcji(akcje, c, waluty):
    """Czy liczba akcji zgadza się z zyskiem i zyskiem na akcję (±30%). Yahoo podaje zysk na akcję w walucie raportu albo w NOK. None, gdy nie da się sprawdzić."""
    zysk, eps, fx = c.get("zysk"), c.get("eps"), waluty.get(c.get("waluta"))
    if not zysk or not eps or abs(eps) < 0.05 or not fx:
        return None
    return any(abs(zysk * m / eps / akcje - 1) <= 0.3 for m in (1, fx))


def wartosci_rynkowe(symbole, yahoo, cele, kursy, waluty, bledy):
    """Wartość rynkowa z Yahoo, a gdy jej brakuje: kurs razy liczba akcji. Liczba akcji sprzeczna z zyskiem na akcję jest odrzucana."""
    import yfinance as yf
    kapy, liczone, porazki = {}, set(), 0
    for s in symbole:
        q, c = yahoo.get(s, {}), cele.get(s, {})
        kapy[s] = q.get("marketCap") or c.get("kap")
        if kapy[s] or not kursy.get(s):
            continue
        mozliwe = [*(c.get("akcje") or []), *([q["sharesOutstanding"]] if (q.get("sharesOutstanding") or 0) > 0 else [])]
        if not any(pasuje_liczba_akcji(x, c, waluty) is not False for x in mozliwe) and porazki < 4:
            try:
                x = yf.Ticker(s + ".OL").get_shares_full(start=str(datetime.now().date() - timedelta(days=200)))
                x = [] if x is None else [float(v) for _, v in sorted(x.dropna().items()) if v > 0]
                mozliwe += x[-1:]
            except Exception as ex:
                porazki += 1
                if porazki == 4:
                    bledy.append(f"Yahoo (liczba akcji): {type(ex).__name__}")
            time.sleep(PRZERWA / 2)
        dobre = [x for x in mozliwe if pasuje_liczba_akcji(x, c, waluty) is not False]
        if dobre:
            kapy[s] = dobre[0] * kursy[s]
            liczone.add(s)
    return kapy, liczone


def niespojne(c, kap, waluty):
    """Czy wartość spółki do sprzedaży zgadza się ze wskaźnikiem Yahoo. Yahoo często nie przelicza waluty raportu, więc oba warianty są poprawne."""
    if c.get("podejrzane"):
        return "sprzedaż w Yahoo nagle zmieniła się o ponad 5 razy"
    fx, y = waluty.get(c.get("waluta")), c.get("ps_yahoo")
    if not (fx and y and y > 0 and kap and (c.get("przychody") or 0) > 0):
        return None
    ps = kap / (c["przychody"] * fx)
    return None if any(abs(x / y - 1) <= 0.3 for x in (ps, ps * fx)) else "wartość spółki i sprzedaż nie zgadzają się ze wskaźnikiem Yahoo"


def fundamenty(symbole, pamiec, bledy):
    """Cele analityków i dane finansowe. Przy blokadzie Yahoo używa zapisanych danych z ostatnich 14 dni."""
    import yfinance as yf
    dzis, porazki = datetime.now().date(), 0
    pola = {"cel": "targetMeanPrice", "min": "targetLowPrice", "max": "targetHighPrice", "srednia": "recommendationMean",
            "roe": "returnOnEquity", "dlug": "totalDebt", "gotowka": "totalCash", "ebitda": "ebitda",
            "fcf": "freeCashflow", "zysk": "netIncomeToCommon", "kap": "marketCap", "cfo": "operatingCashflow",
            "pb": "priceToBook", "wyplata": "payoutRatio", "eps": "trailingEps", "eps_prog": "forwardEps", "exdyw": "exDividendDate", "okres": "mostRecentQuarter",
            "przychody": "totalRevenue", "wzrost": "revenueGrowth", "marza_b": "grossMargins", "ps_yahoo": "priceToSalesTrailing12Months"}
    for s in symbole:
        if porazki >= 6:
            bledy.append("Yahoo ograniczyło zapytania o dane finansowe, część pochodzi z poprzednich dni")
            break
        try:
            i = yf.Ticker(s + ".OL").info or {}
            if not i.get("symbol"):
                raise RuntimeError("pusto")
            stare = pamiec.get(s, {})
            pamiec[s] = {"kiedy": str(dzis), "ile": i.get("numberOfAnalystOpinions"), "sektor": i.get("sector"),
                         "branza": i.get("industry"), "waluta": i.get("financialCurrency"),
                         "akcje": [x for x in (liczba(i.get(k)) for k in ("impliedSharesOutstanding", "sharesOutstanding")) if x and x > 0],
                         **{k: liczba(i.get(v)) for k, v in pola.items()}}
            pilnuj_danych(pamiec[s], stare, dzis)
            porazki = 0
        except Exception:
            porazki += 1
        time.sleep(PRZERWA / 2)
    granica = str(dzis - timedelta(days=14))
    return {s: c for s, c in pamiec.items() if c["kiedy"] >= granica}


def rozwodnienie(symbole, hist, bledy):
    """O ile % wzrosła liczba akcji w rok. Tylko spółki, które niedawno ogłosiły nowe akcje. Przy podziale akcji brak wyniku."""
    import yfinance as yf
    wynik, porazki, rok = {}, 0, datetime.now().date() - timedelta(days=365)
    for s in symbole:
        h = hist.get(s)
        if h is None or ("Stock Splits" in h and (h["Stock Splits"].tail(270) > 0).any()):
            continue
        try:
            x = yf.Ticker(s + ".OL").get_shares_full(start=str(rok - timedelta(days=45)))
            x = [] if x is None else sorted((d.date(), float(v)) for d, v in x.dropna().items() if v > 0)
            if x and x[0][0] <= rok + timedelta(days=60) and x[-1][0] >= datetime.now().date() - timedelta(days=60):
                dawniej = [v for d, v in x if d <= rok] or [x[0][1]]
                zm = (x[-1][1] / dawniej[-1] - 1) * 100
                if 0.5 <= zm <= 500:
                    wynik[s] = liczba(zm, 1)
            porazki = 0
        except Exception as ex:
            porazki += 1
            if porazki >= 4:
                bledy.append(f"Yahoo (liczba akcji): {type(ex).__name__}")
                break
        time.sleep(PRZERWA / 2)
    return wynik


def kursy_walut(waluty, bledy):
    """Ile NOK za jednostkę waluty, w której spółka raportuje."""
    import yfinance as yf
    wynik = {"NOK": 1.0}
    for w in sorted(x for x in waluty if x and x != "NOK"):
        try:
            z = yf.Ticker(w + "NOK=X").history(period="10d")["Close"].dropna()
            wynik[w] = float(z.iloc[-1])
        except Exception:
            bledy.append(f"Brak kursu waluty {w}, wskaźniki spółek w tej walucie są niepełne")
        time.sleep(PRZERWA / 2)
    return wynik


def wskazniki(c, waluty, kurs=None):
    """P/E, EV/EBITDA i FCF liczone samodzielnie z przeliczeniem waluty na NOK. Progi sprawdza przed zaokrągleniem."""
    w = {"pe": None, "strata": None, "ev": None, "fcf": None, "dlug": None, "roe": None, "pb": None, "pe_niepewne": False, "ebitda_ujemna": False,
         "bank": bool(re.match("Banks", c.get("branza") or "")), "finanse": c.get("sektor") == "Financial Services", "kasa": None,
         "wyplata": None if c.get("wyplata") is None else liczba(c["wyplata"] * 100, 0), "gotowka_zysk": None, "zysk_uwagi": [], "prognoza": None, "zapas": None}
    if c.get("roe") is not None:
        w["roe"] = liczba(c["roe"] * 100, 1)
    fx, kap, zysk, eps, eps_prog = waluty.get(c.get("waluta")), c.get("kap"), c.get("zysk"), c.get("eps") or 0, c.get("eps_prog")
    pe = kap / (zysk * fx) if fx and kap and (zysk or 0) > 0 else None
    if zysk is not None:
        w["strata"] = zysk <= 0
    if w["bank"] and pe and kurs and eps > 0 and abs(kurs / eps / pe - 1) > 0.2:
        # kasy z egenkapitalbevis: zysk całego banku i zysk na certyfikat się nie zgadzają, więc liczy się ostrożniejsza liczba
        pe, w["pe_niepewne"] = max(pe, kurs / eps), True
    w["pe"] = liczba(pe, 1)
    if pe is not None and pe < 5:
        w["zysk_uwagi"].append("P/E poniżej 5")
    if w["bank"] and c.get("pb") and pe and w["roe"] and 0.75 <= c["pb"] / (pe * c["roe"]) <= 1.33:
        w["pb"] = liczba(c["pb"], 2)  # pokazywane tylko, gdy zgadza się z P/E i ROE
    # Prognoza zysku na akcję. Skrajny spadek jest pewny tylko w NOK, bo w innych walutach może to być pomyłka jednostek.
    if eps > 0 and eps_prog is not None and (c.get("ile") or 0) >= MIN_ANALITYKOW:
        x = eps_prog / eps
        if x < 0:
            w["prognoza"] = -100.0
        elif x <= 4 and (x >= 0.25 or c.get("waluta") == "NOK"):
            w["prognoza"] = liczba((x - 1) * 100, 1)
    if w["finanse"]:  # dług i EBITDA banków oraz ubezpieczycieli nie mają zwykłego znaczenia
        return w
    ebitda, cfo = c.get("ebitda"), c.get("cfo")
    if cfo is not None and cfo < 0 and c.get("gotowka") is not None:
        w["zapas"] = round(12 * max(0, c["gotowka"]) / -cfo, 1)  # na ile miesięcy starczy gotówki przy zużyciu z ostatniego roku
    if fx and kap and c.get("fcf") is not None:
        w["fcf"] = liczba(c["fcf"] * fx / kap * 100, 1)
    if ebitda is not None:
        w["ebitda_ujemna"] = ebitda <= 0
        if c.get("dlug") is not None and c.get("gotowka") is not None:
            netto = c["dlug"] - c["gotowka"]
            if ebitda > 0:
                w["dlug"] = liczba(netto / ebitda, 1)
                if fx and kap:
                    w["ev"] = liczba((kap + netto * fx) / (ebitda * fx), 1)
            elif netto > 0:
                w["dlug"] = 99.0
    if zysk is not None and cfo is not None:
        w["kasa"] = skala(cfo / zysk, 0.4, 1) if zysk > 0 else 0.5 if cfo > 0 else 0.0
    if (zysk or 0) > 0:
        if cfo is not None:
            w["gotowka_zysk"] = liczba(cfo / zysk * 100, 0)
            if cfo < 0.6 * zysk:
                w["zysk_uwagi"].append("zysk słabo pokryty gotówką")
        if ebitda is not None and ebitda <= 0:
            w["zysk_uwagi"].append("zysk mimo ujemnej EBITDA")
        elif ebitda is not None and zysk > 1.05 * ebitda:
            w["zysk_uwagi"].append("zysk większy niż EBITDA")
    return w


# ---------- Insiderzy ----------
ILE = r"(?<![\d.,])(\d{1,3}(?:[ \u00a0,.]\d{3})+|\d+)"
WALUTA = r"(NOK|kroner|kr\.?|USD|US\$|EUR|GBP|SEK|DKK)"
CENA = r"(\d{1,3}(?:,\d{3})+\.\d+|\d+(?:[ \u00a0]\d{3})*(?:[.,]\d+)?)"
PROGRAM = re.compile(r"opsjon|option|incentive|insentiv|program|tildel|allocat|grant|award|bonus|vederlag|godtgj|"
                     r"remuneration|private placement|rettet emisjon|subscri|tegn(?:et|ing)|lend|utlån|låneavtale|"
                     r"dividend|utbytte|gift|gave|internal|intern |transferred|overfør|ansatte|employees|merger|fusjon|discount|rabatt", re.I)
KUPNO = re.compile(r"kjøpt|kjøper|kjøp av|purchase[ds]?|acquired|bought|buys", re.I)
SPRZEDAZ = re.compile(r"\bsolgt|\bselger|\bsalg av|\bsold\b|\bsells\b|\bsale of|disposed", re.I)
CZYN_KUPNO = re.compile(r"kjøpt|kjøper|purchased|purchases|acquired|bought|buys", re.I)
CZYN_SPRZEDAZ = re.compile(r"\bsolgt|\bselger|\bsold\b|\bsells\b|disposed", re.I)
SZTUKI = re.compile(ILE + r"(?:[ \u00a0]+[^\s\d,.;]+){0,3}?[ \u00a0]+(?:[^\s\d]*aksjer|shares|equity certificates|egenkapitalbevis)\b", re.I)
KURS = re.compile(rf"\b{WALUTA}[ \u00a0]?{CENA}|{CENA}[ \u00a0]?{WALUTA}\b", re.I)
STOPKA = re.compile(r"This information (?:is subject|has been submitted|was submitted)|Denne (?:opplysningen|informasjonen) er|Disse opplysningene er|"
                    r"Contact|Kontakt|For (?:further|more|additional|ytterligere|mer) in|\b(?:About|ABOUT) (?:us|the|[A-ZÆØÅ])|\bOm (?:selskapet|[A-ZÆØÅ])|DISCLOSURE REGULATION")
# wyrazy, które nie są częścią nazwiska
NIE_NAZWISKO = set("""asa as ab plc ltd limited holding holdings invest group capital advisory aps norway norge oslo bermuda hamilton sandnes asker board director directors
company chief officer vice president senior executive chairman chairperson chair chairwoman deputy employee representative member head of finance manager country managing mandatory notification notice
primary insider insiders exchange stock euronext børs growth market abuse regulation class ordinary shares share details report transactions transaction trade trades the an on
following after his her mr ms mrs dr ceo cfo coo cio cto cco chro svp evp vp pdmr pdmrs pca nyse nasdaq ose isin nok usd eur ticker code managers cet form krt mar article
january february march april may june july august september october november december januar februar mars mai juni juli oktober desember
styret styremedlem primærinnsider konsernsjef energi shipping maritime protection people organization engineering commercial investment non independent securities reference through etter kristelig meldepliktig handel for
name reason person reporting position status initial issuer lei nature price volume aggregated date place in by has today was and
development sales marketing operations legal general counsel corporate communication affairs spain uk ireland baltic nordics""".split())
SLOWO = r"[A-ZÆØÅÖÄÉÜ](?:[\w'’\-]+|\.)"
NAZWISKO = re.compile(rf"{SLOWO}(?:[ \u00a0]+(?:(?:von|van|de|du|der|af)[ \u00a0]+)?{SLOWO}){{1,4}}")


def liczba_z(x):
    x = re.sub(r"[ \u00a0]", "", x)
    return float(x.replace(",", "") if re.search(r",\d{3}\.", x) else x.replace(",", "."))


def osoby(t, spolka):
    """Możliwe nazwiska z tekstu, bez nazw firm, tytułów i miejsc."""
    obce = NIE_NAZWISKO | {w.lower() for w in re.findall(r"[\w'’\-]+", spolka)}
    wynik = []
    for m in NAZWISKO.finditer(t):
        if re.match(r"[ \u00a0]*(?:ASA|AS|A/S|AB|ApS|Ltd|Limited|plc|LLC|Inc)\b", t[m.end():]):
            continue  # nazwa firmy
        czesci, ciag = re.split(r"[ \u00a0]+", m[0]), []
        if czesci[-1].rstrip(".").lower() in ("as", "asa", "ltd", "limited", "aps", "ab", "plc"):
            continue
        for w in czesci + [""]:
            if w and w.rstrip(".").lower() not in obce:
                ciag.append(w)
            else:
                if len(ciag) > 1 or (len(ciag) == 1 and re.search(rf"\bM(?:r|s|rs)\.? {re.escape(ciag[0])}", m[0])):
                    wynik.append((m.start(), " ".join(ciag)))
                ciag = []
    return wynik


def rozpoznaj(tytul, tresc, spolka=""):
    """kupno / sprzedaż / program / nieustalone, liczba akcji, kwoty z walutą, kto. Gdy tekst nie jest jednoznaczny, nie zgaduje."""
    czysc = lambda x: re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", html_lib.unescape(x)))
    tresc = STOPKA.split(czysc(tresc))[0]
    tresc = re.sub(r"(\d), (\d{3})(?= (?:ordinary )?(?:shares|aksjer)\b)", r"\1,\2", tresc)  # „38, 252 shares” to jedna liczba
    tresc = re.sub(r"\b(GBP|EUR|USD) ?[£€$] ?(?=\d)", r"\1 ", re.sub(r"interested parties can subscribe", "", tresc, flags=re.I))
    t = czysc(f"{tytul}. ") + tresc
    k, s = bool(KUPNO.search(t)), bool(SPRZEDAZ.search(t))
    if PROGRAM.search(t):
        return "program", None, [], [], t[:400]
    if k == s:
        return "nieustalone", None, [], [], t[:400]
    wzor, zakupy, kto = CZYN_KUPNO if k else CZYN_SPRZEDAZ, [], []
    nazwiska, od = osoby(tresc, spolka), 0
    for m in wzor.finditer(tresc):
        zdanie = re.split(r"\.\s+(?=[A-ZÆØÅ])", tresc[m.end():])[0]
        nast = wzor.search(zdanie)
        zdanie = zdanie[:nast.start()] if nast else zdanie
        szt = SZTUKI.search(zdanie[:120])
        if not szt or re.search(r"\b(?:holds?|owns?|holding|eier|beholdning)\b", zdanie[:szt.start()], re.I):
            continue  # to stan posiadania, a nie transakcja
        n = int(re.sub(r"\D", "", szt[1]))
        reszta, kwota = zdanie[szt.end():], None
        for c in KURS.finditer(reszta):
            przed, po = reszta[max(0, c.start() - 40):c.start()], reszta[c.end():c.end() + 14]
            if not re.search(r"total|samlet", przed, re.I) and (re.search(r"price|pris|kurs", przed, re.I) or re.match(r"[ \u00a0]*(?:,-)?[ \u00a0]*(?:kroner |kr )?(?:per|pr|each)\b", po, re.I)):
                w = (c[1] or c[4]).upper().replace("US$", "USD")
                kwota = [round(n * liczba_z(c[2] or c[3])), "NOK" if w.startswith("KR") else w]
                break
        zakupy.append((n, kwota))
        blisko = [x for p, x in nazwiska if od <= p < m.start()]
        kto += blisko[-1:]
        od = m.end()
    if not kto and nazwiska:
        kto = [nazwiska[0][1]]
    if len(zakupy) > 2:  # najpierw suma, potem lista transakcji: suma liczy się raz
        zakupy = next((zakupy[:i] + zakupy[i + 1:] for i, z in enumerate(zakupy) if 2 * z[0] == sum(x[0] for x in zakupy)), zakupy)
    kwoty = [w for _, w in zakupy]
    return ("kupno" if k else "sprzedaż"), sum(n for n, _ in zakupy) or None, [] if None in kwoty else kwoty, list(dict.fromkeys(kto)), t[:400]


# Część spółek wysyła transakcje insiderów w złej kategorii. Te komunikaty skaner znajduje po tytule.
FRAZY_INSIDER = ("primary insider", "PDMR", "meldepliktig", "notification of trade", "share purchase", "primærinnsider", "close associate")
NIE_INSIDER = re.compile(r"buy-?back|tilbakekjøp|egne aksjer|own shares|agreement|avtale|program|savings|spare", re.I)


def spoza_kategorii(znane, od, do):
    wynik = {}
    for fraza in FRAZY_INSIDER:
        q = urllib.parse.urlencode({"category": "", "issuer": "", "fromDate": od, "toDate": do, "market": "", "messageTitle": fraza})
        for m in pobierz_json(f"{NEWSWEB}/v1/newsreader/list?{q}")["data"]["messages"]:
            kat = {k.get("id") for k in m.get("category") or []}
            wlasne = 1007 in kat and not re.search(r"primary insider|primærinnsider|PDMR", m["title"], re.I)  # spółka kupuje własne akcje
            if m["messageId"] not in znane and 1102 not in kat and not wlasne and not NIE_INSIDER.search(m["title"]):
                wynik[m["messageId"]] = {**m, "issuerSign": m["issuerSign"].strip()}
    return list(wynik.values())


def insiderzy(pamiec, nauczone, bledy):
    do = datetime.now().date()
    od = pierwszy = do - timedelta(days=DNI_INSIDER)
    wynik, komunikaty = [], []
    while od <= do:  # tygodniami, żeby lista nie została ucięta
        kon = min(od + timedelta(days=6), do)
        r = pobierz_json(f"{NEWSWEB}/v1/newsreader/list?category=1102&issuer=&fromDate={od}&toDate={kon}&market=&messageTitle=")
        komunikaty += r["data"]["messages"]
        od = kon + timedelta(days=1)
    try:
        komunikaty += spoza_kategorii({m["messageId"] for m in komunikaty}, pierwszy, do)
    except Exception as ex:
        bledy.append(f"NewsWeb (insiderzy w innych kategoriach): {ex}")
    for m in komunikaty:
        if m.get("test") or m.get("correctedByMessageId"):
            continue
        mid, sym = str(m["messageId"]), m["issuerSign"]
        for kod in m.get("markets") or []:
            if kod in KODY:
                nauczone[sym] = KODY[kod]
        if mid not in pamiec:
            body = pobierz_json(f"{NEWSWEB}/v1/newsreader/message?messageId={mid}")["data"]["message"].get("body") or ""
            pamiec[mid] = {"tytul": m["title"], "tresc": body[:4000]}
        rodzaj, ilosc, kwoty, kto, skrot = rozpoznaj(pamiec[mid]["tytul"], pamiec[mid]["tresc"], m["issuerName"])
        wynik.append({"id": mid, "sym": sym, "spolka": m["issuerName"], "data": m["publishedTime"][:10],
                      "rodzaj": rodzaj, "ilosc": ilosc, "wartosc": None, "kwoty": kwoty, "kto": kto, "tekst": skrot})
    zywe = {w["id"] for w in wynik}
    for mid in [m for m in pamiec if m not in zywe]:
        del pamiec[mid]
    return bez_powtorek(sorted(wynik, key=lambda w: (w["data"], int(w["id"])), reverse=True))


class Tabela(HTMLParser):
    """Wiersze tabeli z wynikami rejestru."""
    def __init__(self):
        super().__init__()
        self.naglowki, self.wiersze, self.komorka = [], [], None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.wiersze.append([])
        elif tag in ("td", "th"):
            self.komorka = []

    def handle_data(self, dane):
        if self.komorka is not None:
            self.komorka.append(dane)

    def handle_endtag(self, tag):
        if tag in ("td", "th") and self.komorka is not None:
            x = " ".join("".join(self.komorka).split())
            (self.naglowki if tag == "th" else self.wiersze[-1] if self.wiersze else []).append(x)
            self.komorka = None


FI_KOLUMNY = {"Publication date": "data", "Issuer": "spolka", "Person discharging managerial responsibilities": "kto", "Position": "rola", "Closely associated": "powiazana",
              "Nature of transaction": "czyn", "Intrument type": "typ", "Instrument type": "typ", "ISIN": "isin", "Volume": "ile", "Price": "cena", "Currency": "waluta", "Status": "status"}
FI_CZYNY = {"Acquisition": "kupno", "Disposal": "sprzedaż", "Pledging": "zastaw", "Allotment": "przydział", "Subscription": "zapisy na nowe akcje", "Gift": "darowizna",
            "Gift - received": "otrzymana darowizna", "Gift - made": "darowizna", "Lending": "pożyczka akcji"}


def rejestr_szwecja(nazwa, isin, od):
    """Wiersze szwedzkiego rejestru dla jednej spółki, bez wpisów nieaktualnych i anulowanych."""
    wynik = []
    for strona in range(1, 6):
        url = FI + "?" + urllib.parse.urlencode({"SearchFunctionType": "Insyn", "Utgivare": nazwa, "Publiceringsdatum.From": od, "button": "search", "Page": strona})
        sprawdz_zgode(url)
        p = Tabela()
        p.feed(pobierz(url))
        kol = {FI_KOLUMNY[n]: i for i, n in enumerate(p.naglowki) if n in FI_KOLUMNY}
        dane = [w for w in p.wiersze if len(w) >= 14]
        if dane and len(kol) < 12:
            raise RuntimeError("zmienił się układ rejestru")
        for w in dane:
            x = {k: w[i] if i < len(w) else "" for k, i in kol.items()}
            if x["isin"] == isin and x["status"] in ("", "Current", "Revised"):
                d, m, r = x["data"].split("/")
                wynik.append({**x, "data": f"{r}-{m}-{d}", "ile": float(x["ile"].replace(",", "")), "cena": float(x["cena"].replace(",", "") or 0)})
        if len(dane) < 10:
            break
    return wynik


def insiderzy_szwecja(znane, bledy):
    """Transakcje insiderów szwedzkich spółek z Oslo. Jedna osoba, jeden dzień i jeden rodzaj to jeden wpis."""
    od, wynik = str(datetime.now().date() - timedelta(days=DNI_INSIDER)), []
    for s, nazwa in SZWECJA.items():
        try:
            wiersze = rejestr_szwecja(nazwa, rynek.ISIN.get(s), od)
        except Exception as ex:
            bledy.append(f"Szwedzki rejestr insiderów ({s}): {ex}")
            continue
        para = {(x["data"], x["ile"], x["cena"], x["czyn"]) for x in wiersze}
        grupy = {}
        for x in wiersze:
            odwrotny = {"Acquisition": "Disposal", "Disposal": "Acquisition"}.get(x["czyn"])
            zwykla = odwrotny and x["typ"] == "Share" and x["cena"] > 0 and (x["data"], x["ile"], x["cena"], odwrotny) not in para  # inaczej to przesunięcie
            rodzaj = FI_CZYNY[x["czyn"]] if zwykla else "program"
            grupy.setdefault((x["data"], x["kto"], rodzaj, x["czyn"]), []).append(x)
        for i, ((data, kto, rodzaj, czyn), g) in enumerate(sorted(grupy.items(), reverse=True)):
            ile = round(sum(x["ile"] for x in g))
            if any(w["sym"] == s and w["rodzaj"] == rodzaj and w["ilosc"] == ile and abs((datetime.fromisoformat(w["data"]) - datetime.fromisoformat(data)).days) <= 7 for w in znane):
                continue  # to samo jest już w NewsWeb
            opis = "; ".join(f"{x['ile']:,.0f}".replace(",", " ") + (f" po {x['cena']:g} {x['waluta']}".replace(".", ",") if x["cena"] else "") for x in g[:6])
            wynik.append({"id": f"fi-{s}-{data}-{i}", "sym": s, "spolka": g[0]["spolka"], "data": data, "rodzaj": rodzaj, "ilosc": ile, "wartosc": None,
                          "kwoty": [[x["ile"] * x["cena"], x["waluta"]] for x in g] if rodzaj != "program" else [], "kto": [kto],
                          "tekst": f"{kto} ({g[0]['rola']}{', osoba lub firma powiązana' if g[0]['powiazana'] == 'Yes' else ''}): {FI_CZYNY.get(czyn, czyn)}, akcje: {opis}. Szwedzki rejestr.",
                          "url": FI + "?" + urllib.parse.urlencode({"SearchFunctionType": "Insyn", "Utgivare": nazwa, "Publiceringsdatum.From": data, "button": "search", "Page": 1})})
    return wynik


# CMB.TECH jest zarejestrowana w Belgii. Rejestr urzędu FSMA jest na licencji CC BY 4.0, a serwis prosi o 30 sekund przerwy.
FSMA, BELGIA = "https://www.fsma.be", {"CMBTO": "158897"}  # symbol: numer spółki w rejestrze
FSMA_POLA = ("Date of publication", "Notifying person", "Declarer Type", "Declarer Related Persons", "Issuer", "Instrument Type", "Instrument ISIN Code", "Transaction Type",
             "Transaction Type Specifications", "Transaction Place", "Transaction Date", "Transaction Currency", "Transaction Quantity", "Transaction Price", "Transaction Amount", "Body")


def insiderzy_belgia(bledy):
    dzis, wynik = datetime.now().date(), []
    for s, nr in BELGIA.items():
        try:
            url = f"{FSMA}/en/transaction-search?" + urllib.parse.urlencode({"issuer": nr, "date[min]": dzis - timedelta(days=DNI_INSIDER), "date[max]": dzis})
            sprawdz_zgode(url)
            time.sleep(20 * PRZERWA)
            lista = pobierz(url)
            if "Transactions" not in lista:
                raise RuntimeError("zmienił się układ rejestru")
            for sciezka in list(dict.fromkeys(re.findall(r'href="(/en/manager-transaction/[\w-]+)"', lista)))[:8]:
                time.sleep(20 * PRZERWA)
                slowa = [x for x in (" ".join(html_lib.unescape(w).split()) for w in re.sub(r"<[^>]+>", "\n", pobierz(FSMA + sciezka)).split("\n")) if x]
                x = {p: slowa[slowa.index(p) + 1] for p in FSMA_POLA if p in slowa[:-1] and slowa[slowa.index(p) + 1] not in FSMA_POLA}
                licz = lambda p: float(x.get(p, "0").replace(".", "").replace(",", "."))
                d, m, r = x["Date of publication"].split("/")
                ile, cena, typ = round(licz("Transaction Quantity")), licz("Transaction Price"), x.get("Transaction Type", "")
                zwykla = x.get("Instrument Type") == "Share" and cena > 0 and "remuneration" not in x.get("Transaction Type Specifications", "")
                rodzaj = "program" if not zwykla else "kupno" if typ.startswith("Purchase") else "sprzedaż" if typ.startswith("Sale") else "program"
                kto = x.get("Declarer Related Persons") or x["Notifying person"]
                wynik.append({"id": f"be-{sciezka.rsplit('/', 1)[1]}", "sym": s, "spolka": x.get("Issuer", s), "data": f"{r}-{m}-{d}", "rodzaj": rodzaj, "ilosc": ile or None, "wartosc": None,
                              "kwoty": [[ile * cena, x["Transaction Currency"]]] if rodzaj != "program" else [], "kto": [kto],
                              "tekst": f"{x['Notifying person']}: {rodzaj if rodzaj != 'program' else 'inna transakcja'}, akcje: " + f"{ile:,}".replace(",", " ") + (f". {x['Body'][:200]}" if x.get("Body") else "") + ". Belgijski rejestr FSMA.",
                              "url": FSMA + sciezka})
        except Exception as ex:
            bledy.append(f"Belgijski rejestr insiderów ({s}): {type(ex).__name__}: {ex}")
    return wynik


def nazwisko(x):
    return x.split()[-1].lower()


def bez_powtorek(lista):
    """Ta sama transakcja ogłoszona po norwesku i po angielsku liczy się raz (zostaje wersja angielska)."""
    norweski = lambda w: bool(re.search(r"\b(?:har|aksjer|kjøpt|solgt|egenkapitalbevis|meldepliktig)\b", w["tekst"], re.I))
    para = lambda w: (w["sym"], w["data"], w["rodzaj"], w["ilosc"], tuple(sorted(nazwisko(k) for k in w["kto"])))
    angielskie = {}
    for w in lista:
        if w["ilosc"] and not norweski(w):
            angielskie.setdefault(para(w), []).append(int(w["id"]))
    wynik = []
    for w in lista:
        ids = angielskie.get(para(w), []) if w["ilosc"] and norweski(w) else []
        bliski = next((i for i in ids if abs(i - int(w["id"])) <= 5), None)
        if bliski is None:
            wynik.append(w)
        else:
            ids.remove(bliski)
    return wynik


def policz_wartosci(lista, waluty):
    """Wartość transakcji w NOK. Bez kursu waluty zostaje „nie wiem”."""
    for t in lista:
        kwoty = t.pop("kwoty")
        if kwoty and all(waluty.get(w) for _, w in kwoty):
            t["wartosc"] = round(sum(k * waluty[w] for k, w in kwoty))


def skupiska(lista, wykresy):
    """Kto kupował w ostatnich tygodniach, według spółki. Różne osoby liczą się po nazwisku."""
    grupy, wynik = {}, []
    for t in lista:
        if t["rodzaj"] == "kupno":
            grupy.setdefault(t["sym"], []).append(t)
    for s, g in grupy.items():
        osoby_ = {}
        for t in sorted(g, key=lambda t: t["data"]):
            for k in t["kto"]:
                osoby_.setdefault(nazwisko(k), k)
        pierwszy, w = min(t["data"] for t in g), wykresy.get(s) or []
        wtedy = next((k for d, k in reversed(w) if d <= pierwszy), None)
        znane = [t["wartosc"] for t in g if t["wartosc"] is not None]
        wynik.append({"sym": s, "spolka": g[0]["spolka"], "osoby": list(osoby_.values()), "bez_nazwiska": sum(not t["kto"] for t in g), "zakupy": len(g),
                      "wartosc": sum(znane) if znane else None, "bez_kwoty": len(g) - len(znane), "pierwszy": pierwszy,
                      "ostatni": max(t["data"] for t in g), "zmiana": liczba((w[-1][1] / wtedy - 1) * 100, 1) if wtedy and w else None})
    return sorted(wynik, key=lambda x: (-len(x["osoby"]), -x["zakupy"], -(x["wartosc"] or 0)))


# Rodzaj komunikatu po kategorii NewsWeb i tytule. Kolejność ma znaczenie: pierwszy pasujący wygrywa.
TAGI = (
    ("ostrzezenie", re.compile(r"profit warning|resultatvarsel|nedjuster|(?:lower|reduc|cut|withdraw)\w* (?:its |the )?(?:\w+ )?guidance|impairment|nedskriv|going concern|insolven|konkurs|bankrupt|\bdefault\b|covenant|waiver", re.I)),
    ("emisja", re.compile(r"private placement|rettet emisjon|rights issue|fortrinnsrett|repair (?:offering|issue)|reparasjonsemisjon|subsequent offering|share issue|emisjon", re.I)),
    ("przejecie", re.compile(r"\bacqui(?:re|res|red|sition)\b|\bmerger\b|oppkjøp|fusjon|\bdivest|tender offer|mandatory offer|\bsalg av (?!egne)|\bkjøp av (?!egne)", re.I)),
    ("kontrakt", re.compile(r"\bcontracts?\b|kontrakt|\bawarded\b|rammeavtale|framework agreement|(?<!in )\borders?\b(?! to)|letter of (?:intent|award)", re.I)),
)
NIE_TAG = re.compile(r"\bbonds?\b|obligasjon|senior|\bnotes?\b|tap issue|general meeting|generalforsamling|options?\b|opsjon|share purchase|own shares|egne|equity certificates|employee|ansatte", re.I)


def tablica():
    """Ważne komunikaty z ostatnich 7 dni oraz spółki, które w ostatnich 30 dniach skupowały własne akcje."""
    dzis, wynik, skup = datetime.now().date(), {}, set()

    def lista(od, do, kat=""):
        q = urllib.parse.urlencode({"category": kat, "issuer": "", "fromDate": od, "toDate": do, "market": "", "messageTitle": ""})
        return [m for m in pobierz_json(f"{NEWSWEB}/v1/newsreader/list?{q}")["data"]["messages"] if not m.get("test") and not m.get("correctedByMessageId")]
    for n in range(8):
        dzien = dzis - timedelta(days=n)
        if dzien.weekday() > 4:
            continue
        for m in lista(dzien, dzien):
            kat, tytul = {k.get("id") for k in m.get("category") or []}, " ".join(m["title"].split())
            if 1006 in kat:
                tag = "wlasciciel"
            elif kat & {1001, 1002, 1003}:
                tag = "wyniki"
            elif kat & {1007, 1102, 1105, 1008, 1101} or NIE_TAG.search(tytul):
                continue
            else:
                tag = next((t for t, wzor in TAGI if wzor.search(tytul)), None)
            if tag:  # norweska i angielska wersja tego samego dnia to jeden wpis
                klucz = (m["issuerSign"].strip(), tag, m["publishedTime"][:13]) if tag != "wlasciciel" else m["messageId"]
                wynik.setdefault(klucz, {"id": str(m["messageId"]), "sym": m["issuerSign"].strip(), "data": m["publishedTime"][:10], "tag": tag, "tytul": tytul[:140]})
    for a, b in ((30, 16), (15, 0)):
        skup |= {m["issuerSign"].strip() for m in lista(dzis - timedelta(days=a), dzis - timedelta(days=b), 1007)
                 if re.search(r"buy-?back|tilbakekjøp|repurchase|acquisition of own|purchase of own|kjøp av egne", m["title"], re.I) and not re.search(r"employee|ansatte|incentive|savings|spare", m["title"], re.I)}
    return sorted(wynik.values(), key=lambda x: (x["data"], x["id"]), reverse=True), skup


def emisje():
    """Komunikaty o nowych akcjach, które rozwadniają obecnych akcjonariuszy."""
    do, wynik = datetime.now().date(), {}
    for fraza in ("private placement", "rettet emisjon", "rights issue", "fortrinnsrettet emisjon", "reparasjonsemisjon"):
        q = urllib.parse.urlencode({"category": "", "issuer": "", "fromDate": do - timedelta(days=DNI_EMISJE),
                                    "toDate": do, "market": "", "messageTitle": fraza}, quote_via=urllib.parse.quote)
        for m in pobierz_json(f"{NEWSWEB}/v1/newsreader/list?{q}")["data"]["messages"]:
            if m.get("test") or re.search(r"\bbonds?\b|obligasjon|sertifikat|senior notes|mandatory notif|meldepliktig", m["title"], re.I):
                continue
            w = {"data": m["publishedTime"][:10], "id": str(m["messageId"]), "tytul": m["title"]}
            if w["data"] >= wynik.get(m["issuerSign"], w)["data"]:
                wynik[m["issuerSign"]] = w
    return wynik


# ---------- Dywidendy: ex-day i dzień wypłaty z komunikatów „Key information relating to cash dividend” ----------
DYW_TYTUL, DYW_DNI = re.compile(r"(?=.*(?:key info|nøkkelinfo))(?=.*(?:dividend|utbytte|distribution))", re.I), 340
DYW_EX = re.compile(r"\bex[- ]?(?:dividend )?(?:date|dato|dag)\b(?![^:]{0,25}(?:new york|nyse|nasdaq|stockholm))", re.I)
DYW_DATA = re.compile(r"(\d{4})-(\d\d)-(\d\d)|(\d{1,2})[./](\d{1,2})[./](\d{4})|(\d{1,2})(?:st|nd|rd|th|\.)?\s+([a-z]{3})[a-z]*\.?,?\s+(\d{4})|([a-z]{3})[a-z]*\.?\s+(\d{1,2})(?:st|nd|rd|th)?,?\s+(\d{4})", re.I)
DYW_KWOTA = re.compile(r"(?:dividend amount|utbyttebel[øo]p|dividend per share|utbytte per aksje|amount)[^:]{0,60}:\s*(.{0,60})", re.I)
DYW_WYPLATA = re.compile(r"(?:payment (?:date|day)|pay date|distribution date|utbetalingsdato|betalingsdato|date of payment)(.{0,330})", re.I)
DYW_KONIEC = re.compile(r"dividend amount|record date|date of approval|other information|last day|declared|vedtaksdato|siste dag|\bex[- ]?dat", re.I)
DYW_WALUTA = re.compile(r"\b(NOK|USD|EUR|SEK|DKK|GBP)\b", re.I)
MIESIACE = {"jan": 1, "feb": 2, "mar": 3, "apr": 4, "may": 5, "mai": 5, "jun": 6, "jul": 7, "aug": 8, "sep": 9, "oct": 10, "okt": 10, "nov": 11, "dec": 12, "des": 12}


def daty_z(t):
    wynik = []
    for m in DYW_DATA.finditer(t):
        g = m.groups()
        r, mies, d = (g[0], g[1], g[2]) if g[0] else (g[5], g[4], g[3]) if g[3] else (g[8], MIESIACE.get(g[7].lower()), g[6]) if g[6] else (g[11], MIESIACE.get(g[9].lower()), g[10])
        try:
            wynik.append(str(datetime(int(r), int(mies), int(d)).date()))
        except (TypeError, ValueError):
            continue
    return wynik


def terminy_dywidendy(tresc):
    """Lista wypłat z jednego komunikatu. Przy kilku datach wypłaty liczy się ta dla akcji w VPS, czyli z Oslo."""
    t, wynik = " ".join((tresc or "").split()), []
    ex = list(DYW_EX.finditer(t))
    for i, m in enumerate(ex):
        po = t[m.end():ex[i + 1].start() if i + 1 < len(ex) else m.end() + 700]
        d = daty_z(po[:60])
        if not d:
            continue
        calosc = t[ex[i - 1].start() if i else 0:m.start()] + " " + po
        kwota = (DYW_KWOTA.search(calosc) or [None, ""])[1]
        ile, wal = re.search(r"\d+(?:[.,]\d+)?", kwota), DYW_WALUTA.search(kwota) or DYW_WALUTA.search((re.search(r"(?:currency|valuta)[^:]{0,5}:(.{0,8})", calosc, re.I) or [None, ""])[1])
        w = DYW_WYPLATA.search(po)
        czesc = DYW_KONIEC.split(w[1])[0] if w else ""
        dw = daty_z(czesc)
        wyplata = None if not dw else dw[-1] if len(dw) > 1 and re.search(r"vps|oslo", czesc, re.I) else dw[0]
        wynik.append({"ex": d[0], "wyplata": wyplata if wyplata and wyplata >= d[0] else None,
                      "kwota": liczba(ile[0].replace(",", ".")) if ile and wal else None, "waluta": wal[1].upper() if wal else None})
    return wynik


def dywidendy(limit=None):
    """Dla każdej spółki: ostatnia dywidenda i wszystkie ogłoszone przyszłe, oraz czy przeczytano wszystko.
    Przeczytane komunikaty są zapamiętane. Limit w sekundach: resztę, od najnowszych, dokończy następne uruchomienie."""
    dzis, pam, lista, razem, start = datetime.now().date(), wczytaj("dywidendy.json", {}), {}, {}, time.monotonic()
    for fraza in ("key information", "nøkkelinformasjon"):
        for a, b in ((DYW_DNI, 171), (170, 0)):
            q = urllib.parse.urlencode({"category": "", "issuer": "", "fromDate": dzis - timedelta(days=a), "toDate": dzis - timedelta(days=b),
                                        "market": "", "messageTitle": fraza}, quote_via=urllib.parse.quote)
            for m in pobierz_json(f"{NEWSWEB}/v1/newsreader/list?{q}")["data"]["messages"]:
                if not m.get("test") and not m.get("correctedByMessageId") and DYW_TYTUL.search(m["title"]):
                    lista[str(m["messageId"])] = m
    nowe, calosc = {k: pam[k] for k in lista if k in pam}, True
    for mid in sorted((k for k in lista if k not in pam), key=int, reverse=True):
        if limit and time.monotonic() - start > limit:
            calosc = False
            break
        m = lista[mid]
        nowe[mid] = {"sym": m["issuerSign"].strip(), "data": m["publishedTime"][:10],
                     "terminy": terminy_dywidendy(pobierz_json(f"{NEWSWEB}/v1/newsreader/message?messageId={mid}")["data"]["message"].get("body"))}
    zapisz(DANE / "dywidendy.json", nowe)
    for mid, x in sorted(nowe.items(), key=lambda y: (y[1]["data"], int(y[0]))):
        for w in x["terminy"]:
            razem.setdefault(x["sym"], {})[w["ex"]] = {**w, "id": mid}
    wynik = {}
    for s, x in razem.items():
        l = sorted(x.values(), key=lambda y: y["ex"])
        wynik[s] = [y for y in l if y["ex"] < str(dzis)][-1:] + [y for y in l if y["ex"] >= str(dzis)]
    return wynik, calosc


def dodaj_dywidendy(raport, limit=None):
    """Wpisuje terminy do raportu. Data z komunikatu spółki ma pierwszeństwo przed datą z Yahoo."""
    (d, calosc), dzis = dywidendy(limit), str(datetime.now().date())
    for s in raport["spolki"]:
        s["dywidendy"] = d.get(s["sym"], [])
        przyszle = [x["ex"] for x in s["dywidendy"] if x["ex"] >= dzis]
        if przyszle:
            s["exdyw"] = przyszle[0]
    raport["dyw_dzien"] = dzis if calosc else None
    return sum(bool(s["dywidendy"]) for s in raport["spolki"])


# ---------- Nowe na giełdzie ----------
FRAZY = [("admission to trading", 365), ("first day of trading", 365), ("first trading day", 365),  # fraza w tytule, ile dni wstecz
         ("to list", 120), ("contemplated", 90), ("initial public offering", 90)]
NIE_AKCJE = re.compile(r"\bbonds?\b|obligasjon|\bnotes\b|certificate|sertifikat|commercial paper|warrant|preferred|voting rights|"
                       r"subscription right|exclusive|split|new shares|delist|\bETF\b", re.I)
WNIOSEK = re.compile(r"received application for admission to trading( as a transfer from .+?)?(?:\s*[-–]\s*|\s+)(.+)$", re.I)
DECYZJA = re.compile(r"decision on admission to trading\s*[-–]?\s*(.+)$", re.I)
PIERWSZY = re.compile(r"first (?:day of trading|trading day)", re.I)
ZAPOWIEDZ = re.compile(r"(?:contemplated|intention|intends?|plans?|planned|terms for the).*(?:\blist(?:ing)?\b|admission|initial public offering)", re.I)
LISTA_Z_DNIA = "2026-12-23"  # data listy w rynek.py; starsze komunikaty jej nie zmieniają
PRZENOSINY = re.compile(r"share exchange|redomicil|name change|change of name", re.I)
WAZNE_DNI = {"Zapowiedź": 90, "Wniosek": 45, "Zgoda giełdy": 45}  # po tylu dniach bez debiutu wpis znika


def rynek_z_tytulu(tytul):
    m = re.search(r"Euronext (Growth|Expand)|(?:Euronext )?(Oslo Børs)(?! [-–])", tytul)
    return None if not m else m[1] or m[2]


def skrot_nazwy(n):
    n = re.sub(r"\(.*?\)|[.,]", "", n).lower().strip()
    return re.sub(r"(?:\s+(?:asa|as|ab|ltd|limited|plc|corp|corporation|sa|nv|a/s|se))+$", "", n).strip()


def komunikaty_o_debiutach(bledy, nauczone):
    """Wnioski, zgody, zapowiedzi i pierwsze dni notowań z NewsWeb, pogrupowane według spółki."""
    do, wszystkie = datetime.now().date(), {}
    for fraza, dni in FRAZY:
        q = urllib.parse.urlencode({"category": "", "issuer": "", "fromDate": do - timedelta(days=dni), "toDate": do, "market": "",
                                    "messageTitle": fraza}, quote_via=urllib.parse.quote)
        r = pobierz_json(f"{NEWSWEB}/v1/newsreader/list?{q}")["data"]
        if r.get("overflow"):
            bledy.append(f"NewsWeb: lista „{fraza}” jest ucięta, może brakować debiutu")
        for m in r["messages"]:
            if not m.get("test") and not m.get("correctedByMessageId"):
                wszystkie[m["messageId"]] = m
    zdarzenia, symbol_nazwy = [], {}
    for m in sorted(wszystkie.values(), key=lambda m: m["publishedTime"]):
        tytul, sym = re.sub(r"\s+", " ", m["title"]).strip(), m["issuerSign"].strip()
        rynki = [KODY[k] for k in m.get("markets") or [] if k in KODY]
        if NIE_AKCJE.search(tytul) or sym.endswith("_OLD") or (m.get("markets") and not rynki):
            continue
        sym = None if sym == "-" else sym
        w, d = WNIOSEK.search(tytul), DECYZJA.search(tytul)
        if w:
            etap, nazwa = "Wniosek", w[2]
        elif d:
            etap, nazwa = "Zgoda giełdy", d[1]
        elif PIERWSZY.search(tytul) and sym:
            etap, nazwa = "Pierwszy dzień", m["issuerName"]
        elif ZAPOWIEDZ.search(tytul):
            etap, nazwa = "Zapowiedź", m["issuerName"] if sym else re.split(r"\s[-–]\s|:\s", tytul)[0]
        else:
            continue
        if sym:
            symbol_nazwy[skrot_nazwy(nazwa)] = symbol_nazwy[skrot_nazwy(m["issuerName"])] = sym
        z_tytulu = rynek_z_tytulu(re.sub(r"^Euronext Oslo Børs [-–] ", "", tytul))
        zdarzenia.append({"sym": sym, "nazwa": nazwa.strip(), "etap": etap, "data": m["publishedTime"][:10], "id": str(m["messageId"]), "tytul": tytul,
                          "rynek": z_tytulu if etap in ("Zapowiedź", "Pierwszy dzień") and z_tytulu else (rynki or [z_tytulu])[0],
                          "przenosiny": bool(w and w[1]) or bool(PRZENOSINY.search(tytul))})
    spolki = {}
    for z in zdarzenia:
        klucz = z["sym"] or symbol_nazwy.get(skrot_nazwy(z["nazwa"])) or skrot_nazwy(z["nazwa"])
        spolki.setdefault(klucz, []).append(z)
        if z["sym"] and z["etap"] in ("Zgoda giełdy", "Pierwszy dzień"):
            if z["data"] >= str(do - timedelta(days=60)) and not z["przenosiny"]:
                POTWIERDZONE.add(z["sym"])
            if z["rynek"] and (z["sym"] not in rynek.WSZYSTKIE or z["etap"] == "Pierwszy dzień" and z["data"] > LISTA_Z_DNIA):
                nauczone[z["sym"]] = z["rynek"]
    return spolki


def nowe_na_gieldzie(spolki, pelna, nauczone):
    """Dzieli komunikaty na zapowiedzi, debiuty z ostatniego roku i zmiany rynku. Spółka z dawną historią kursu nie jest debiutem."""
    dzis, wynik = datetime.now().date(), []
    rok_temu, etapy = str(dzis - timedelta(days=365)), []
    for z in spolki.values():  # przerwa ponad 100 dni to osobna sprawa, np. debiut w marcu i zmiana rynku w listopadzie
        for x in z:
            if x is z[0] or (datetime.fromisoformat(x["data"]) - datetime.fromisoformat(etapy[-1][-1]["data"])).days > 100:
                etapy.append([])
            etapy[-1].append(x)
    for z in etapy:
        ost, sym = z[-1], next((x["sym"] for x in reversed(z) if x["sym"]), None)
        h = pelna.get(sym)
        notowana_od = str(h.index[0].date()) if h is not None else None
        # kurs istniał już wcześniej (albo spółka jest na liście i nie wiemy, od kiedy): to zmiana rynku lub nazwy
        dawna = bool(notowana_od and notowana_od < str(datetime.fromisoformat(z[0]["data"]).date() - timedelta(days=3)))
        pierwsze = [x for x in z if x["etap"] == "Pierwszy dzień"]
        w = {"sym": sym, "nazwa": ost["nazwa"], "id": ost["id"], "etap": ost["etap"],
             "rynek": next((x["rynek"] for x in reversed(z) if x["rynek"]), None), "data": ost["data"], "kurs": None, "zmiana": None, "kurs_od": None}
        if dawna or any(x["przenosiny"] for x in z):
            formalne = [x for x in z if x["etap"] != "Zapowiedź"]
            if h is not None and h.index[-1].date() >= dzis - timedelta(days=10) and formalne and (pierwsze or any(x["przenosiny"] for x in z)) and formalne[-1]["data"] >= rok_temu:
                wynik.append({**w, "typ": "zmiana", "id": formalne[-1]["id"], "data": formalne[-1]["data"],
                              "rynek": pierwsze[-1]["rynek"] if pierwsze else rynek.rynek(sym, nauczone)})
        elif pierwsze or notowana_od:
            od = pierwsze[0]["data"] if pierwsze else notowana_od
            if od >= rok_temu and (h is not None or od >= str(dzis - timedelta(days=14))):  # stare i bez kursu: już nie jest notowana
                if h is not None and len(h):
                    k = h["Close"]
                    w["kurs"], w["zmiana"] = liczba(k.iloc[-1]), liczba((float(k.iloc[-1]) / float(k.iloc[0]) - 1) * 100, 1) if len(k) > 1 else None
                    w["kurs_od"] = notowana_od if notowana_od > str(datetime.fromisoformat(od).date() + timedelta(days=7)) else None
                wynik.append({**w, "typ": "debiut", "etap": "Notowana", "data": od, "id": (pierwsze or z)[0]["id"]})
        elif ost["data"] >= str(dzis - timedelta(days=WAZNE_DNI[ost["etap"]])):
            wynik.append({**w, "typ": "wkrotce"})
    return sorted(wynik, key=lambda x: x["data"], reverse=True)


# ---------- Krótkie pozycje ----------
def shorty():
    """Suma jawnych krótkich pozycji (od 0,5% kapitału) teraz i 30 dni temu, według ISIN."""
    granica, wynik = str(datetime.now().date() - timedelta(days=30)), {}
    for i in pobierz_json(SHORTY):
        ev = sorted(i.get("events") or [], key=lambda x: x["date"], reverse=True)
        if ev:
            dawniej = next((x["shortPercent"] for x in ev if x["date"][:10] <= granica), 0)
            teraz = ev[0]["shortPercent"] or 0
            stary = next((x for x in ev if x["date"][:10] <= granica), {})
            po, przed = ({p["positionHolder"]: p["shortPercent"] for p in x.get("activePositions") or []} for x in (ev[0], stary))
            ruchy = [[k, przed.get(k), po.get(k)] for k in {**po, **przed} if abs((po.get(k) or 0) - (przed.get(k) or 0)) >= 0.095]
            wynik[i["isin"]] = {"teraz": round(teraz, 2), "zmiana": round(teraz - (dawniej or 0), 2), "data": ev[0]["date"][:10],
                                "kto": [[p["positionHolder"], p["shortPercent"]] for p in ev[0].get("activePositions") or []],
                                "ruchy": sorted(ruchy, key=lambda r: -abs((r[2] or 0) - (r[1] or 0)))}
    return wynik


# ---------- Forum ----------
def forum(stare):
    watki = {}
    for strona in range(STRON_FORUM):
        for t in pobierz_json(f"{FORUM}/latest.json?page={strona}")["topic_list"]["topics"]:
            tagi = [g if isinstance(g, str) else g.get("name", "") for g in t.get("tags") or []]
            sym = next((g[:-3].upper() for g in tagi if g.lower().endswith("_ol")), None)
            if sym:
                watki[str(t["id"])] = (sym, int(t["posts_count"]))
    ruch = {}
    for wid, (sym, posty) in watki.items():
        r = ruch.setdefault(sym, {"id": wid, "nowe": None})
        if wid in stare:
            r["nowe"] = (r["nowe"] or 0) + max(0, posty - stare[wid])
    return ruch, {**stare, **{w: p for w, (_, p) in watki.items()}}


# ---------- Ocena ----------
def skala(x, zero, maks):
    return max(0.0, min(1.0, (x - zero) / (maks - zero)))


def srednia(*x):
    x = [v for v in x if v is not None]
    return statistics.mean(x) if x else None


def sk(x, zero, maks):
    return None if x is None else skala(x, zero, maks)


def pkt_dywidenda(y):
    """Bez skoków: pełne punkty od 6 do 8%, połowa przy 12%, zero od 20%, bo bardzo wysoka dywidenda zwykle nie jest trwała."""
    return skala(y, 0, 6) if y <= 8 else 1 - (y - 8) / 8 if y <= 12 else skala(y, 20, 12) / 2


def trend(d):
    if d["sr200"] is None or d["m6"] is None:
        return None
    return (skala(d["sr200"], -15, 15) + skala(d["m6"], -20, 30)) / 2


def zloz(czesci, wagi):
    p = {k: v for k, v in czesci.items() if v is not None}
    waga = sum(wagi[k] for k in p)
    pokrycie = round(100 * waga / sum(wagi.values()))
    if pokrycie < MIN_DANYCH:
        return None, pokrycie
    return 100 * sum(wagi[k] * v for k, v in p.items()) / waga, pokrycie


def pkt_insider(transakcje, d, wykres):
    """0-5 pkt: większy i świeższy zakup liczy się bardziej; mniej, gdy kurs już uciekł o ponad 10%."""
    naj = 0
    for t in transakcje:
        p = 5 if (t["wartosc"] or 0) >= 1_000_000 else 3 if (t["wartosc"] or 0) >= 100_000 else 1
        if t["data"] < str(datetime.now().date() - timedelta(days=14)):
            p /= 2
        wtedy = next((k for dt, k in reversed(wykres) if dt <= t["data"]), None)
        if wtedy and d["kurs"] / wtedy > 1.10:
            p /= 2
        naj = max(naj, p)
    return naj


def pkt_short(sh):
    if not sh:
        return 0
    return -(3 if sh["teraz"] >= 5 else 1 if sh["teraz"] >= 2 else 0) - (2 if sh["zmiana"] >= 0.5 else 0)


def z_brakami(*x):
    """Średnia, w której nieznany wskaźnik liczy się neutralnie (50/100), żeby brak danych nie poprawiał oceny."""
    return None if all(v is None for v in x) else statistics.mean(0.5 if v is None else v for v in x)


def po_korektach(w, d):
    """Insiderzy i shorty (do 5 pkt) oraz kara za niepewny zysk i ryzyko emisji. Zwraca ocenę i wynik sprzed limitu, jeśli limit zadziałał."""
    if w is None:
        return None, None
    w = max(0, min(100, round(w + max(-5, min(5, d["pkt_insider"] + d["pkt_short"])))))
    if len(d["zysk_uwagi"]) == 1:
        w = max(0, w - 5)
    return (LIMIT_NIEPEWNY, w) if (len(d["zysk_uwagi"]) > 1 or d["ryzyko_emisji"]) and w > LIMIT_NIEPEWNY else (w, None)


def ocena(d):
    """Jakość, wycena, trend i dywidenda. Banki i inne finanse: tylko wskaźniki, które mają dla nich sens."""
    y = d["dyw"]
    if d["bank"]:
        jakosc, wycena = sk(d["roe"], 4, 16), 0.0 if d["strata"] else sk(d["pe"], 18, 7)
    elif d["finanse"]:
        jakosc, wycena = sk(d["roe"], 0, 20), 0.0 if d["strata"] else sk(d["pe"], 30, 8)
    else:
        jakosc = z_brakami(sk(d["roe"], 0, 20), sk(d["dlug"], 4, 0), d["kasa"])
        wycena = z_brakami(0.0 if d["strata"] else sk(d["pe"], 30, 8), 0.0 if d["ebitda_ujemna"] else sk(d["ev"], 16, 4), sk(d["fcf"], 0, 12))
    if wycena is not None and d["prognoza"] is not None and d["prognoza"] <= -15:
        wycena /= 2  # tanio tylko na tle zysku, który ma spaść
    elif wycena is not None and d["szczyt_cyklu"]:
        wycena /= 2  # surowiec słabnie, a fundusze shortują albo insiderzy sprzedają
    czesci = {
        "jakosc": jakosc,
        "wycena": wycena,
        "trend": trend(d),
        # bez pokrycia: zero punktów
        "dywidenda": None if y is None else 0.0 if d["dyw_uwaga"] else pkt_dywidenda(y),
    }
    if d["szczyt_cyklu"] and czesci["dywidenda"] is not None:
        czesci["dywidenda"] /= 2
    dodatkowe = {**czesci, "cel": sk(d["cel"], 0, 40) if (d["analitycy"] or 0) >= MIN_ANALITYKOW else None, "rewizja": sk(d["rewizja"], -10, 10)}
    d["warianty"] = {n: po_korektach(zloz({k: dodatkowe[k] for k in wagi}, wagi)[0], d)[0] for n, wagi in WARIANTY.items()}
    w, pokrycie = zloz(czesci, WAGI)
    d["czesci"] = {k: None if v is None else round(v * 100) for k, v in czesci.items()}
    d["wklad"] = None
    if w is None:
        return None, pokrycie
    # brak całej części liczy się jako połowa jej punktów, żeby luka w danych nie podnosiła oceny
    pelne = {k: 0.5 if v is None else v for k, v in czesci.items()}
    w = sum(WAGI[k] * v for k, v in pelne.items())
    dod = max(-5, min(5, d["pkt_insider"] + d["pkt_short"]))
    d["wklad"] = {**{k: round(WAGI[k] * v, 1) for k, v in pelne.items()}, "sygnaly": dod}
    przed = w + dod
    w, bez_limitu = po_korektach(w, d)
    if bez_limitu:
        d["ocena_bez_limitu"] = bez_limitu
    if d["zysk_uwagi"] or d["ryzyko_emisji"]:
        d["wklad"]["kara"] = round(w - max(0, min(100, przed)), 1)
    return w, pokrycie


def braki(d):
    """Których z najważniejszych wskaźników brakuje. Strata i ujemna EBITDA to wiedza, a nie brak danych."""
    w = {"ROE": d["roe"], "P/E": 0 if d["strata"] else d["pe"], "trend": trend(d), "dywidenda": d["dyw"]}
    if not d["finanse"]:
        w.update({"dług": d["dlug"], "gotówka z działalności": d["kasa"], "EV/EBITDA": 0 if d["ebitda_ujemna"] else d["ev"], "wolna gotówka": d["fcf"]})
    return [k for k, v in w.items() if v is None], len(w)


def ocena_stara(d):
    w, _ = zloz({"cel": sk(d["cel"], 0, 40) if (d["analitycy"] or 0) >= MIN_ANALITYKOW else None,
                 "wycena": sk(d["pe"], 30, 8), "trend": trend(d),
                 "dywidenda": sk(d["dyw"], 0, 8) if d["dyw"] is not None and d["dyw"] <= 25 else None}, WAGI_STARE)
    return None if w is None else round(w)


# ---------- Unicorn: szybko rosnące spółki ----------
UNI_WAGI = {"wzrost": 20, "ciaglosc": 15, "netto": 15, "przeplywy": 15, "marza": 15, "bez_emisji": 10, "wycena": 5, "insiderzy": 5}
UNI_KAP, UNI_OBROT, UNI_PRZYCHODY, UNI_WZROST, UNI_TERAZ = (100e6, 25e9), 100_000, 20e6, 0.20, 0.15  # NOK, NOK dziennie, NOK rocznie, wzrost sprzedaży


def uni_kandydat(c, kap, obrot, waluty):
    """Mała lub średnia spółka z prawdziwą sprzedażą, z dowolnej branży."""
    fx = waluty.get(c.get("waluta"))
    return bool(fx and kap and UNI_KAP[0] <= kap <= UNI_KAP[1] and (obrot or 0) >= UNI_OBROT and (c.get("przychody") or 0) * fx >= UNI_PRZYCHODY)


def wyniki_roczne(symbole, pamiec, bledy):
    """Sprzedaż, EBITDA i liczba akcji z kilku lat. Odświeżane co tydzień, bo zmieniają się rzadko."""
    import yfinance as yf
    dzis, porazki = datetime.now().date(), 0
    for s in symbole:
        if s in pamiec and "bilans" in pamiec[s] and pamiec[s]["kiedy"] >= str(dzis - timedelta(days=7)):
            continue
        try:
            spolka = yf.Ticker(s + ".OL")
            t = spolka.income_stmt
            if t is None or t.empty:
                pamiec[s], porazki = {"kiedy": str(dzis), "lata": [], "bilans": []}, 0  # Yahoo nie ma danych tej spółki, to nie blokada
                continue

            def wiersz(*nazwy, z=t):
                return next((z.loc[n] for n in nazwy if n in z.index), None)
            pola = (wiersz("Total Revenue", "Operating Revenue"), wiersz("EBITDA", "Normalized EBITDA"), wiersz("Diluted Average Shares", "Basic Average Shares"))
            lata = [[str(k.date()), *(None if p is None else liczba(p[k], 0) for p in pola)] for k in sorted(t.columns)]
            pamiec[s] = {"kiedy": str(dzis), "lata": [x for x in lata if x[1]], "bilans": []}
            porazki = 0
            time.sleep(PRZERWA / 2)
            b = spolka.balance_sheet
            if b is not None and not b.empty:
                pola = [wiersz(*n, z=b) for n in (("Total Debt",), ("Goodwill",), ("Total Assets",), ("Current Assets",), ("Current Liabilities",))]
                pamiec[s]["bilans"] = [[str(k.date()), *(None if p is None else liczba(p[k], 0) for p in pola)] for k in sorted(b.columns)][-3:]
        except Exception as ex:
            porazki += 1
            if porazki >= 6:
                bledy.append(f"Yahoo (wyniki roczne): {type(ex).__name__}, część spółek w zakładce Unicorn ma niepełne dane")
                break
        time.sleep(PRZERWA / 2)
    return {s: x for s, x in pamiec.items() if x["kiedy"] >= str(dzis - timedelta(days=45))}


UNI_SKOK = 3.0  # wzrost ponad 300% to zwykle prawie zerowa sprzedaż rok wcześniej, więc się nie liczy


def unicorn(d, c, lata, bilans, waluty):
    """Ocena wzrostu 0-100, niezależna od głównej. Nieznany składnik liczy się jako połowa punktów, a przy ponad trzech brakach nie ma oceny."""
    def zm(a, b):
        return b / a - 1 if a and b and a > 0 else None
    lata = [x for x in lata if x[1] and x[1] > 0][-4:]
    swieze = bool(lata) and lata[-1][0] >= str(datetime.now().date() - timedelta(days=550))
    rok = zm(lata[-2][1], lata[-1][1]) if swieze and len(lata) > 1 else None
    rok_wczesniej = zm(lata[-3][1], lata[-2][1]) if swieze and len(lata) > 2 else None
    kw = c.get("wzrost")  # ostatni kwartał lub półrocze wobec tego samego okresu rok wcześniej
    fx = waluty.get(c.get("waluta"))
    if swieze and fx and lata[-1][1] * fx < UNI_PRZYCHODY:
        return None  # w ostatnim roku prawie nie było sprzedaży
    skok = any(x is not None and x > UNI_SKOK for x in (kw, rok))
    kw, rok, rok_wczesniej = (None if x is not None and x > UNI_SKOK else x for x in (kw, rok, rok_wczesniej))
    znane = [min(x, 1.5) for x in (kw, rok) if x is not None]
    if not znane or statistics.mean(znane) < UNI_WZROST or min(znane) < 0 or (kw is not None and kw < UNI_TERAZ):
        return None
    sensowna = lambda x: x if x is not None and -3 <= x <= 1 else None
    marze = [sensowna(x[2] / x[1]) if x[2] is not None else None for x in lata] if swieze else []
    teraz, dawniej = (marze[-1], marze[-2]) if len(marze) > 1 else (None, None)
    if teraz is None and c.get("ebitda") is not None and c.get("przychody"):
        teraz = sensowna(c["ebitda"] / c["przychody"])
    akcje = zm(lata[-2][3], lata[-1][3]) if swieze and len(lata) > 1 else None
    akcje = None if akcje is not None and akcje > UNI_SKOK else akcje if akcje is not None else d["nowych"] / 100 if d.get("nowych") is not None else None
    na_akcje = lambda x: None if x is None else (1 + min(x, 1.5)) / (1 + max(akcje or 0, 0)) - 1  # podwojenie sprzedaży przez podwojenie liczby akcji to nie wzrost
    lat = [zm(a[1], b[1]) for a, b in zip(lata, lata[1:])] if swieze else []
    ciagle = sum(x > 0 for x in lat) / len(lat) if len(lat) >= 2 else None
    tempo = srednia(sk(None if kw is None or rok is None else kw - rok, -0.2, 0.2), sk(None if rok is None or rok_wczesniej is None else rok - rok_wczesniej, -0.2, 0.2))
    ebitda, cfo = c.get("ebitda"), None if d["finanse"] else c.get("cfo")
    netto = None if d["finanse"] or c.get("dlug") is None or c.get("gotowka") is None else c["dlug"] - c["gotowka"]
    krotnosc = netto / ebitda if netto is not None and netto > 0 and (ebitda or 0) > 0 else None
    kasa = None if netto is None else 1.0 if netto <= 0 else skala(krotnosc, 3, 0) if krotnosc is not None else 0.0
    if kasa is not None and d["zapas"] is not None:
        kasa = min(kasa, skala(d["zapas"], 6, 24))  # gotówka netto nie pomoże, gdy zaraz się skończy
    b0, b1 = bilans[-2:] if len(bilans) > 1 and swieze else (None, None)  # [data, dług, wartość firmy, aktywa, obrotowe, krótkie zobowiązania]
    dlug_skok = (b1[1] - b0[1]) / b1[3] if b1 and b1[1] is not None and b0[1] is not None and b1[3] else None
    zmiana_marzy = None if teraz is None or dawniej is None else teraz - dawniej
    skok_marzy = zmiana_marzy is not None and zmiana_marzy > 0.15 and dawniej > 0
    ps = d["kap"] / (c["przychody"] * fx) if fx and c.get("przychody") and d["kap"] else None
    wzrost = statistics.mean([na_akcje(x) for x in (kw, rok) if x is not None])
    czesci = {
        "wzrost": skala(wzrost, 0, 0.5),
        "ciaglosc": tempo if ciagle is None else ciagle if tempo is None else (2 * ciagle + tempo) / 3,
        "netto": kasa,
        "przeplywy": None if cfo is None else 0.0 if cfo <= 0 else skala(cfo / ebitda, 0, 0.7) if (ebitda or 0) > 0 else 1.0,
        "marza": srednia(sk(c.get("marza_b"), 0.2, 0.7), sk(teraz, -0.3, 0.2), 0.5 if skok_marzy else sk(zmiana_marzy, -0.1, 0.1)),
        "bez_emisji": srednia(sk(akcje, 0.25, 0.0), sk(dlug_skok, 0.2, 0.0)),
        "wycena": sk(ps / (10 * wzrost) if ps is not None and wzrost > 0.02 else None, 4, 0.5),
        "insiderzy": d["pkt_insider"] / 5,
    }
    przejecie = bool(rok is not None and rok > 0.3 and b1 and (
        b1[2] is not None and b1[2] > 1.35 * (b0[2] or 0) and b1[3] and b1[2] - (b0[2] or 0) > 0.05 * b1[3]
        or b1[2] is None and b1[3] and b0[3] and b1[3] > 1.4 * b0[3] and dlug_skok is not None and dlug_skok > 0.05))
    brak = sum(v is None for v in czesci.values())
    proc = lambda x: None if x is None else liczba(x * 100, 0)
    return {"ocena": None if brak > 3 else round(sum(UNI_WAGI[k] * (0.5 if v is None else v) for k, v in czesci.items())),
            "czesci": {k: None if v is None else round(v * 100) for k, v in czesci.items()}, "kw": proc(kw), "rok": proc(rok), "marza": proc(teraz), "marza_byla": proc(dawniej),
            "skok": skok, "przejecie": przejecie, "skok_marzy": skok_marzy, "zysk_bez_kasy": bool((ebitda or 0) > 0 and cfo is not None and cfo < 0),
            "duzy_dlug": krotnosc is not None and krotnosc > 3, "krotkie_dlugi": bool(not d["finanse"] and b1 and b1[4] and b1[5] and b1[5] > b1[4]), "przelom": bool(teraz is not None and dawniej is not None and teraz > 0 >= dawniej), "ps": liczba(ps, 1), "akcje": proc(akcje), "marza_b": proc(c.get("marza_b")),
            "lata": [x[:3] for x in lata], "waluta": c.get("waluta"), "bio": (c.get("branza") or "") in ("Biotechnology", "Drug Manufacturers - Specialty & Generic")}


# ---------- Historia ----------
def otworz_baze():
    b = sqlite3.connect(DANE / "historia.sqlite")
    b.execute("""CREATE TABLE IF NOT EXISTS dni(data TEXT, sym TEXT, kurs REAL, ocena REAL, stara REAL, cel_kr REAL,
        analitycy INT, pe REAL, ev REAL, fcf REAL, dlug REAL, dyw REAL, short REAL, obrot REAL, plynna INT, PRIMARY KEY(data, sym))""")
    for kolumna, typ in (("wersja", "INT"), ("wklad", "TEXT"), ("z_analitykami", "REAL"), ("bez_trendu", "REAL"), ("unicorn", "REAL")):
        if kolumna not in [k[1] for k in b.execute("PRAGMA table_info(dni)")]:
            b.execute(f"ALTER TABLE dni ADD COLUMN {kolumna} {typ}")
    stary = DANE / "historia.json"  # przejęcie historii z poprzedniej wersji
    if stary.exists():
        for dzien, x in wczytaj("historia.json", {}).items():
            b.executemany("INSERT OR IGNORE INTO dni(data,sym,kurs,stara,plynna) VALUES(?,?,?,?,?)",
                          [(dzien, s, v[0], v[1], int(v[1] is not None)) for s, v in x.items()])
        b.commit()
        stary.rename(DANE / "historia.json.przeniesiona")
    return b


def sprawdz_kompletnosc(b, spolki, dzis):
    """Zatrzymuje skan, gdy danych jest dużo mniej niż ostatnio. Po tygodniu bez dobrego skanu przepuszcza, żeby strona nie stanęła na zawsze."""
    dzien = b.execute("SELECT MAX(data) FROM dni WHERE data>=? AND wersja IS NOT NULL", (str(dzis - timedelta(days=7)),)).fetchone()[0]
    if not dzien:
        return
    pola = ("pe", "ev", "fcf", "dlug")
    bylo = b.execute("SELECT COUNT(*), COUNT(ocena), COUNT(pe)+COUNT(ev)+COUNT(fcf)+COUNT(dlug) FROM dni WHERE data=? AND wersja IS NOT NULL", (dzien,)).fetchone()
    a = [d for d in spolki if d["swieza"]]
    jest = (len(a), sum(d["ocena"] is not None for d in a), sum(d[p] is not None for d in a for p in pola))
    for nazwa, x, y, prog in zip(("spółek ze świeżym kursem", "ocenionych spółek", "wskaźników finansowych"), jest, bylo, (MIN_SPOLEK, MIN_SPOLEK, MIN_WSKAZNIKOW)):
        if y and 100 * x < prog * y:
            raise SystemExit(f"Za mało danych: {x} {nazwa}, a w skanie z {dzien} było {y}. Na stronie zostaje poprzedni ranking.")


def rewizje(b):
    """Cel sprzed 30-90 dni, żeby zobaczyć, czy analitycy podnoszą czy obniżają prognozy."""
    d = datetime.now().date()
    q = """SELECT sym, cel_kr, MAX(data) FROM dni WHERE cel_kr IS NOT NULL AND analitycy>=? AND data BETWEEN ? AND ? GROUP BY sym"""
    return {s: c for s, c, _ in b.execute(q, (MIN_ANALITYKOW, str(d - timedelta(days=90)), str(d - timedelta(days=30))))}


def zmiany_ocen(b, spolki, dzis):
    """Ocena dziś na tle najstarszego skanu z ostatnich 7 dni i składniki, które ją zmieniły. Tylko te same zasady oceny."""
    od = b.execute("SELECT MIN(data) FROM dni WHERE data>=? AND data<? AND wersja=? AND ocena IS NOT NULL",
                   (str(dzis - timedelta(days=7)), str(dzis), WERSJA_OCENY)).fetchone()[0]
    stare = {s: (o, json.loads(w) if w else None) for s, o, w in
             b.execute("SELECT sym,ocena,wklad FROM dni WHERE data=? AND wersja=?", (od, WERSJA_OCENY))} if od else {}
    for d in spolki:
        byla, w0 = stare.get(d["sym"], (None, None))
        w1 = d.pop("wklad", None)
        d["zmiana_oceny"] = None if byla is None or d["ocena"] is None or not d["swieza"] else round(d["ocena"] - byla)
        d["powody"] = []
        if d["zmiana_oceny"] and w0 and w1:
            if {k for k in w0 if k in WAGI} != {k for k in w1 if k in WAGI}:  # inny zestaw danych przesuwa wszystkie składniki
                d["powody"].append(["dane", None])
            r = {k: round(w1.get(k, 0) - w0.get(k, 0), 1) for k in {**w0, **w1}}
            d["powody"] += sorted(([k, v] for k, v in r.items() if abs(v) >= 1), key=lambda x: -abs(x[1]))[:3]
    return od


def historia_ocen(b, dzis):
    """Oceny z ostatniego roku według obecnych zasad: codziennie przez 30 dni, wcześniej co tydzień."""
    wynik, tydzien = {}, {}
    for s, dzien, o in b.execute("SELECT sym,data,ocena FROM dni WHERE wersja=? AND ocena IS NOT NULL AND data>=? ORDER BY data",
                                 (WERSJA_OCENY, str(dzis - timedelta(days=366)))):
        d = datetime.strptime(dzien, "%Y-%m-%d").date()
        if d < dzis - timedelta(days=30):
            if tydzien.get(s) == d.isocalendar()[:2]:
                continue
            tydzien[s] = d.isocalendar()[:2]
        wynik.setdefault(s, []).append([dzien, round(o)])
    return {s: x for s, x in wynik.items() if len(x) > 1}


def zwrot(h, dzien):
    """Wynik w % od następnej sesji po dniu rankingu do dziś, z dywidendami i po uwzględnieniu podziału akcji."""
    k = h["Adj Close"] if "Adj Close" in h else h["Close"]
    k = k.dropna()
    od = k[[str(x.date()) > dzien for x in k.index]]
    return (float(od.iloc[-1]) / float(od.iloc[0]) - 1) * 100 if len(od) > 1 and od.iloc[0] else None


def test_unicorn(uni):
    """Średni i typowy wynik 10 najwyżej ocenionych spółek z zakładki Unicorn."""
    r = [v[1] for v in sorted(uni, key=lambda v: (-v[2], v[0]))[:10]]
    z = [x for x in r if x is not None]
    return {"ile": len(r), "srednia": round(statistics.mean(z), 1), "mediana": round(statistics.median(z), 1)} if len(r) >= 5 and len(z) * 5 >= len(r) * 4 else None


def porownanie_metod(w):
    """Dla każdej metody: wynik grupy najwyższych ocen i jej przewaga nad grupą najniższych."""
    wynik = {}
    for nazwa, i in (("glowna", 2), ("z_analitykami", 4), ("bez_trendu", 5)):
        g = grupy_ocen(w, i)
        a, z = (g[0]["srednia"], g[4]["srednia"]) if g else (None, None)
        wynik[nazwa] = {"grupa1": a, "roznica": None if a is None or z is None else round(a - z, 1)}
    return wynik


def grupy_ocen(w, i_oceny=2):
    """Pięć równych grup, od najwyższych ocen (1) do najniższych (5). Skład jest ustalony przed liczeniem wyników."""
    sklad = sorted((v for v in w if v[i_oceny] is not None), key=lambda v: (-v[i_oceny], v[0]))
    if len(sklad) < 50:
        return None
    wynik, n = [], len(sklad)
    for i in range(5):
        g = sklad[n * i // 5:n * (i + 1) // 5]
        z = [v[1] for v in g if v[1] is not None]
        wynik.append({"ile": len(g), "znane": len(z), "od": round(g[-1][i_oceny]), "do": round(g[0][i_oceny]),
                      "srednia": round(statistics.mean(z), 1) if len(z) * 5 >= len(g) * 4 else None,
                      "mediana": round(statistics.median(z), 1) if len(z) * 5 >= len(g) * 4 else None})
    return wynik


def zmiany_top10(b, spolki, dzis):
    """Kto wszedł do dziesiątki i kto z niej wypadł od poprzedniego skanu z tymi samymi zasadami."""
    od = b.execute("SELECT MAX(data) FROM dni WHERE data<? AND wersja=?", (str(dzis), WERSJA_OCENY)).fetchone()[0]
    teraz = [d["sym"] for d in sorted((d for d in spolki if d["plynna"] and d["swieza"] and d["ocena"] is not None), key=lambda d: (-d["ocena"], d["sym"]))[:10]]
    dawniej = [s for (s,) in b.execute("SELECT sym FROM dni WHERE data=? AND wersja=? AND plynna=1 AND ocena IS NOT NULL ORDER BY ocena DESC,sym LIMIT 10", (od, WERSJA_OCENY))] if od else teraz
    return {"od": od, "teraz": teraz, "nowe": [s for s in teraz if s not in dawniej], "wypadly": [s for s in dawniej if s not in teraz]}


def sprawdzian(b, hist, cykliczne=frozenset()):
    """Średni wynik top 10 na tle średniej wszystkich płynnych spółek z tego samego dnia.
    Skład top 10 jest ustalany przed liczeniem wyników. Brak danych jest pokazywany, nie zastępowany kolejną spółką."""
    wynik, dzis = [], datetime.now().date()
    for dni in (7, 30, 90, 180, 365):
        dzien = b.execute("SELECT MAX(data) FROM dni WHERE data<=? AND data>=?",
                          (str(dzis - timedelta(days=dni)), str(dzis - timedelta(days=dni + 14)))).fetchone()[0]
        if not dzien:
            continue
        w, uni, znikle, wersja = [], [], 0, 0
        for s, k, o, st, we, wa, wt, un, pl in b.execute("SELECT sym,kurs,ocena,stara,wersja,z_analitykami,bez_trendu,unicorn,plynna FROM dni WHERE data=?", (dzien,)).fetchall():
            if zbedny(s) or not k:
                continue
            wersja = max(wersja, we or 0)
            r = zwrot(hist[s], dzien) if s in hist else None
            if s not in hist:
                ost = b.execute("SELECT kurs,data FROM dni WHERE sym=? AND kurs IS NOT NULL ORDER BY data DESC LIMIT 1", (s,)).fetchone()
                if ost[1] < str(dzis - timedelta(days=10)):  # od ponad 10 dni bez kursu: zniknęła z giełdy, liczy się ostatni kurs
                    r, znikle = (ost[0] / k - 1) * 100, znikle + 1
            if pl:
                w.append((s, r, o, st, wa, wt))
            if un is not None:
                uni.append((s, r, un))

        def top(i):
            sklad = sorted((v for v in w if v[i] is not None), key=lambda v: -v[i])[:10]
            znane = [v[1] for v in sklad if v[1] is not None]
            pelny = len(sklad) == 10 and len(znane) >= 8
            return (round(statistics.mean(znane), 1) if pelny else None), len(znane), [v[0] for v in sklad], round(statistics.median(znane), 1) if pelny else None
        znane = [v[1] for v in w if v[1] is not None]
        if znane:
            (n, ile, sp, med), (st, _, _, _) = top(2), top(3)
            wynik.append({"od": dzien, "nowy": n, "po_kosztach": None if n is None else round(n - 2 * KOSZT, 1), "mediana": med, "stary": st,
                          "obx": zwrot(INDEKS["obx"], dzien) if "obx" in INDEKS and INDEKS["obx"].index[0].date() <= datetime.fromisoformat(dzien).date() else None,
                          "rynek": round(statistics.mean(znane), 1), "rynek_mediana": round(statistics.median(znane), 1), "spolki": sp,
                          "znikle": znikle, "ile": ile, "wersja": wersja, "grupy": grupy_ocen(w), "bez_cyklu": grupy_ocen([v for v in w if v[0] not in cykliczne]), "unicorn": test_unicorn(uni), "metody": porownanie_metod(w)})
    return wynik


def main():
    WWW.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(TU / "strona.html", WWW / "index.html")
    bledy, dzis = [], datetime.now().date()
    nauczone, baza = wczytaj("rynki.json", {}), otworz_baze()
    moje = {}
    for para in re.split(r"[,;\n]+", os.environ.get("MOJE_AKCJE", "")):  # np. "PUBLI=100, FRO=5"
        if para.strip():
            m = re.fullmatch(r"\s*([A-Za-z0-9]+)\s*[=:]\s*(\d+)\s*", para)
            if m:
                moje[m[1].upper()] = int(m[2])
            else:
                bledy.append("Sekret MOJE_AKCJE ma zły zapis. Wzór: PUBLI=100, FRO=5")

    print("Nowe na giełdzie...", flush=True)
    debiuty = {}
    try:
        debiuty = komunikaty_o_debiutach(bledy, nauczone)
    except Exception as ex:
        bledy.append(f"NewsWeb (nowe na giełdzie): {ex}")

    print("Lista spółek z Yahoo...", flush=True)
    yahoo = {s: q for s, q in lista_z_zapasem(bledy).items() if not zbedny(s)}
    symbole = sorted(rynek.WSZYSTKIE | set(yahoo) | POTWIERDZONE)

    print("Transakcje insiderów...", flush=True)
    pam, ins = wczytaj("newsweb.json", {}), []
    try:
        ins = insiderzy(pam, nauczone, bledy)
        zapisz(DANE / "rynki.json", nauczone)
    except Exception as ex:
        bledy.append(f"NewsWeb (insiderzy): {ex}")
    ins = sorted(ins + insiderzy_szwecja(ins, bledy) + insiderzy_belgia(bledy), key=lambda w: w["data"], reverse=True)
    zapisz(DANE / "newsweb.json", pam)

    nowe_akcje, krotkie = {}, None
    try:
        nowe_akcje = emisje()
    except Exception as ex:
        bledy.append(f"NewsWeb (emisje akcji): {ex}")
    print("Ważne komunikaty...", flush=True)
    wazne, skup = [], set()
    try:
        wazne, skup = tablica()
    except Exception as ex:
        bledy.append(f"NewsWeb (ważne komunikaty): {type(ex).__name__}: {ex}")
    print("Krótkie pozycje...", flush=True)
    try:
        krotkie = shorty()
    except Exception as ex:
        bledy.append(f"Finanstilsynet (krótkie pozycje): {ex}")

    print("Forum...", flush=True)
    ruch = {}
    try:
        ruch, posty = forum(wczytaj("forum.json", {}))
        zapisz(DANE / "forum.json", posty)
    except Exception as ex:
        bledy.append(f"Forum TekInvestor: {ex}")

    print(f"Kursy {len(symbole)} spółek...", flush=True)
    try:
        hist = historia_kursow(symbole)
    except Exception as ex:
        raise SystemExit(f"Nie udało się pobrać kursów z Yahoo: {ex}. Poprzedni raport zostaje bez zmian.")
    dopisane = dopisz_ostatnia(hist, yahoo)
    if dopisane:
        print(f"Ostatnia sesja dopisana z notowań: {dopisane} spółek", flush=True)
    pelna, rok_temu = hist, dzis - timedelta(days=366)  # dwa lata potrzebuje tylko test rankingu
    hist = {s: x for s, x in ((s, h[[d.date() >= rok_temu for d in h.index]]) for s, h in pelna.items()) if len(x)}
    if len(hist) < 50:
        raise SystemExit(f"Yahoo zwróciło tylko {len(hist)} spółek. Poprzedni raport zostaje bez zmian.")

    nowe = nowe_na_gieldzie(debiuty, pelna, nauczone)
    debiut = {n["sym"]: n["data"] for n in nowe if n["typ"] == "debiut"}

    print("Surowce i waluty...", flush=True)
    towary = surowce(bledy) + waluty_nb(bledy) + stopy(bledy) + losos(bledy) + prad(bledy)
    for x in towary:
        x["slabnie"] = x["sym"] in SLABNIE and x.get("wobec_roku") is not None and x["wobec_roku"] <= -SLABNIE[x["sym"]]
    towar = {x["sym"]: x for x in towary}

    print("Dane finansowe i cele analityków, to potrwa kilka minut...", flush=True)
    kolej = sorted(hist, key=lambda s: (s not in moje, -(yahoo.get(s, {}).get("marketCap") or 0)))
    cele = fundamenty(kolej, wczytaj("fundamenty.json", {}), bledy)
    zapisz(DANE / "fundamenty.json", cele)
    waluty = kursy_walut({c.get("waluta") for c in cele.values()} | {w for t in ins for _, w in t["kwoty"]}, bledy)
    policz_wartosci(ins, waluty)
    kapy, liczone = wartosci_rynkowe(hist, yahoo, cele, {s: float(h["Close"].iloc[-1]) for s, h in hist.items()}, waluty, bledy)
    print(f"Wartość rynkowa policzona z liczby akcji: {', '.join(sorted(liczone)) or 'brak'}, nadal nieznana: {', '.join(sorted(s for s in hist if not kapy[s])) or 'brak'}", flush=True)
    uni = [s for s in hist if uni_kandydat(cele.get(s, {}), kapy[s], z_historii(hist[s])["obrot"], waluty)]
    print(f"Wyniki roczne {len(uni)} kandydatów na szybki wzrost...", flush=True)
    roczne = wyniki_roczne(uni, wczytaj("wzrost.json", {}), bledy)
    zapisz(DANE / "wzrost.json", roczne)
    nowych = rozwodnienie(sorted(set(nowe_akcje) & set(hist)), pelna, bledy)
    dawne_cele = rewizje(baza)

    kupno = {}
    for t in ins:
        if t["rodzaj"] == "kupno":
            kupno.setdefault(t["sym"], []).append(t)
    sprzedaz = {t["sym"] for t in ins if t["rodzaj"] == "sprzedaż" and (t["wartosc"] or 0) >= 1_000_000}
    spolki, wykresy = [], {x["sym"]: x.pop("wykres") for x in towary}
    for s in symbole:
        if s not in hist:
            continue
        try:
            q, c, d = yahoo.get(s, {}), cele.get(s, {}), z_historii(hist[s])
            wykresy[s] = d.pop("wykres")
            r = rynek.rynek(s, nauczone)
            isin = rynek.ISIN.get(s)
            raport = q.get("earningsTimestampStart") or q.get("earningsTimestamp")
            raport = str(datetime.fromtimestamp(raport).date()) if raport else None
            exdyw = str(datetime.fromtimestamp(c["exdyw"], timezone.utc).date()) if c.get("exdyw") else None
            branza = BRANZE.get(s, c.get("branza"))
            d.update({
                "sym": s, "rytm": rytm_dywidendy(pelna[s], dzis), "nazwa": q.get("longName") or q.get("shortName") or s, "rynek": r, "isin": isin, "ask": rynek.ask(s, r, dzis),
                "dane_uwaga": niespojne(c, kapy[s], waluty), "branza": branza, "sektor": c.get("sektor"), "kap": liczba(kapy[s], 0), "kap_liczona": s in liczone,
                "cykl": None if not branza else bool(re.search(r"marine|shipping|oil|gas", branza, re.I)),
                **wskazniki({**c, "kap": kapy[s]}, waluty, d["kurs"]), "analitycy": c.get("ile"), "srednia": c.get("srednia"),
                "cel_kr": c.get("cel"), "cel_min": c.get("min"), "cel_max": c.get("max"),
                "cel": liczba((c["cel"] / d["kurs"] - 1) * 100, 1) if c.get("cel") and d["kurs"] else None,
                "rewizja": liczba((c["cel"] / dawne_cele[s] - 1) * 100, 1) if c.get("cel") and dawne_cele.get(s) else None,
                "insider_kupno": len(kupno.get(s, [])), "forum": ruch.get(s), "emisja": nowe_akcje.get(s), "skup": s in skup, "nowych": nowych.get(s),
                "short": None if krotkie is None or not isin else krotkie.get(isin, {"teraz": 0, "zmiana": 0, "data": None, "kto": []}),
                "raport": raport if raport and raport >= str(dzis) else None,
                "exdyw": exdyw if exdyw and exdyw >= str(dzis - timedelta(days=5)) else None,
                "okres": str(datetime.fromtimestamp(c["okres"], timezone.utc).date()) if c.get("okres") else None,
                "debiut": debiut.get(s), "plynna": bool(d["obrot"] and d["obrot"] >= MIN_OBROT), "moja": s in moje,
                "swieza": d["data"] >= str(dzis - timedelta(days=10)),
            })
            d["dyw_uwaga"] = bool((d["dyw"] or 0) > 0 and (
                (d["wyplata"] or 0) > 100 or (d["fcf"] is not None and d["fcf"] < 0) or d["dyw"] > 50))
            zrodlo = towar.get(surowiec_spolki(s, branza))
            d["surowiec"] = {"sym": zrodlo["sym"], "nazwa": zrodlo["nazwa"], "zmiana": zrodlo["wobec_roku"]} if zrodlo and zrodlo.get("slabnie") else None
            d["szczyt_cyklu"] = bool(d["surowiec"] and (s in sprzedaz or (d["short"] or {}).get("zmiana", 0) >= 0.5))
            d["ryzyko_emisji"] = bool((d["zapas"] is not None and d["zapas"] < MIN_ZAPAS) or ((d["nowych"] or 0) >= DUZO_AKCJI and d["fcf"] is not None and d["fcf"] < 0))
            d["pkt_insider"], d["pkt_short"] = pkt_insider(kupno.get(s, []), d, wykresy[s]), pkt_short(d["short"])
            d["ocena"], d["pokrycie"] = ocena(d)
            d["unicorn"] = unicorn(d, c, roczne.get(s, {}).get("lata", []), roczne.get(s, {}).get("bilans", []), waluty) if s in uni else None
            d["stara"] = ocena_stara(d)
            d["stary_raport"] = bool(d["okres"] and d["okres"] < str(dzis - timedelta(days=STARY_RAPORT)))
            d["braki"], d["wskaznikow"] = braki(d)
            d["niepelne"] = len(d["braki"]) * 3 > d["wskaznikow"]
            spolki.append(d)
        except Exception as ex:  # błąd jednej spółki nie zatrzymuje całego skanu
            wykresy.pop(s, None)
            bledy.append(f"{s}: pominięta, błąd danych ({type(ex).__name__}: {ex})")

    print("Terminy dywidend...", flush=True)
    try:
        print(f"Terminy dywidend: {dodaj_dywidendy({'spolki': spolki})} spółek")
        dyw_dzien = str(dzis)
    except Exception as ex:
        dyw_dzien = None
        bledy.append(f"NewsWeb (terminy dywidend): {type(ex).__name__}: {ex}")
    wyplaty = {"spolki": spolki}
    try:
        print(f"Historia dywidend: {dodaj_wyplaty(wyplaty)} spółek", flush=True)
    except Exception as ex:
        bledy.append(f"Yahoo (historia dywidend): {type(ex).__name__}: {ex}")
    # udziały w portfelu: na stronę trafiają tylko procenty
    wart = {d["sym"]: moje[d["sym"]] * d["kurs"] for d in spolki if moje.get(d["sym"])}
    for d in spolki:
        d["udzial"] = round(100 * wart[d["sym"]] / sum(wart.values()), 1) if d["sym"] in wart else None

    sprawdz_kompletnosc(baza, spolki, dzis)
    test = sprawdzian(baza, pelna, {d["sym"] for d in spolki if d["cykl"] is not False or d["sym"] in LOSOS_SPOLKI})
    wklady = {d["sym"]: d.get("wklad") for d in spolki}
    oceny_od = zmiany_ocen(baza, spolki, dzis)
    baza.executemany("""INSERT OR REPLACE INTO dni(data,sym,kurs,ocena,stara,cel_kr,analitycy,pe,ev,fcf,dlug,dyw,short,obrot,plynna,wersja,wklad,z_analitykami,bez_trendu,unicorn)
        VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""", [
        (str(dzis), d["sym"], d["kurs"], d["ocena"], d["stara"], d["cel_kr"], d["analitycy"], d["pe"], d["ev"], d["fcf"], d["dlug"],
         d["dyw"], d["short"]["teraz"] if d["short"] else None, d["obrot"], int(d["plynna"]), WERSJA_OCENY,
         json.dumps(wklady[d["sym"]]) if wklady[d["sym"]] else None, *(d["warianty"][n] for n in ("z_analitykami", "bez_trendu")), (d["unicorn"] or {}).get("ocena")) for d in spolki if d["swieza"]])
    baza.execute("UPDATE dni SET wklad=NULL WHERE data<?", (str(dzis - timedelta(days=14)),))  # potrzebne tylko do wyjaśnienia zmian z tygodnia
    baza.commit()
    oceny, top10 = historia_ocen(baza, dzis), zmiany_top10(baza, spolki, dzis)
    for d in spolki:
        d.pop("warianty", None)
    ile_dni, od_dnia = baza.execute("SELECT COUNT(DISTINCT data), MIN(data) FROM dni WHERE wersja=?", (WERSJA_OCENY,)).fetchone()
    baza.close()

    brak = sorted(set(rynek.WSZYSTKIE) - {d["sym"] for d in spolki})
    if brak:
        bledy.append(f"Brak kursu w Yahoo ({len(brak)}): " + ", ".join(brak))
    # trzecia liczba w punkcie wykresu to średnia z 200 dni, liczona z dwóch lat kursów
    srednie = {}
    for s in {d["sym"] for d in spolki}:
        sr = pelna[s]["Close"].rolling(200).mean().dropna()
        srednie[s] = {str(d.date()): liczba(float(v)) for d, v in sr.items()}
    minuty = {"t": [], "k": {}}
    try:
        minuty = kursy_minutowe(sorted(srednie), pelna)
    except Exception as ex:
        bledy.append(f"Yahoo (kursy z ostatnich dni do wykresu): {type(ex).__name__}: {ex}")
    # wykres roczny ma co drugi dzień, a krótkie zakresy (2 i 3 tygodnie) potrzebują każdej sesji
    dni = {s: [[str(d.date()), liczba(float(v))] for d, v in pelna[s]["Close"].tail(24).items()] for s in srednie}
    zapisz(WWW / "wykresy.json", {**{s: [[*x, srednie[s].get(x[0])] for x in w] if s in srednie else w for s, w in wykresy.items()}, "_dni": dni, "_min": minuty})
    zapisz(WWW / "dane.json", {"czas": datetime.now(timezone.utc).isoformat(), "dyw_dzien": dyw_dzien, "wyplaty_dzien": wyplaty.get("wyplaty_dzien"), "spolki": spolki, "surowce": towary, "nowe": nowe, "insiderzy": ins, "komunikaty": [x for x in wazne if x["sym"] in {d["sym"] for d in spolki}],
                               "skupiska": skupiska(ins, wykresy), "oceny": oceny, "oceny_od": oceny_od,
                               "sprawdzian": test, "bledy": bledy, "wagi": WAGI, "top10": top10, "uni_wagi": UNI_WAGI,
                               "min_analitykow": MIN_ANALITYKOW, "historia": {"dni": ile_dni, "od": od_dnia}, "wersja": WERSJA_OCENY, "koszt": KOSZT, "min_zapas": MIN_ZAPAS,
                               "tryb": {"schedule": "automatyczny", "workflow_dispatch": "ręczny"}.get(os.environ.get("GITHUB_EVENT_NAME")),
                               "oczekiwane": len(set(symbole) - {n["sym"] for n in nowe if n["typ"] == "wkrotce"}), "dni": DNI_INSIDER, "dni_emisje": DNI_EMISJE})
    print(f"Gotowe: {len(spolki)} spółek, {len(ins)} komunikatów insiderów, {len(bledy)} uwag")
    print(f"Unicorn: {sum((d['unicorn'] or {}).get('ocena') is not None for d in spolki)} spółek z oceną wzrostu, kandydaci {len(uni)}, z wynikami rocznymi {sum(s in roczne for s in uni)}")
    print(f"Komunikaty: {len(wazne)}, skup akcji: {len(skup)}, niespójne dane Yahoo: {sum(bool(d['dane_uwaga']) for d in spolki)}, stopy: {sum(x['grupa'] == 'Stopy procentowe' for x in towary)}")
    print(f"Szwedzki rejestr: {sum(t['id'].startswith('fi-') for t in ins)} wpisów, belgijski: {sum(t['id'].startswith('be-') for t in ins)}")
    print(f"Zakupy insiderów: {sum(t['rodzaj'] == 'kupno' for t in ins)}, spółki kupowane przez kilka osób: "
          f"{sum(len(x['osoby']) > 1 for x in skupiska(ins, wykresy))}, zmiany shortów: "
          f"{sum(bool(d['short'] and abs(d['short']['zmiana']) >= 0.1) for d in spolki)}, oceny porównane z: {oceny_od or 'brak historii'}")
    print("Surowce na tle roku: " + ", ".join(f"{x['nazwa']} {x['wobec_roku']}%{' SŁABNIE' if x['slabnie'] else ''}" for x in towary if x["sym"] in SLABNIE))
    print(f"Ostrzeżenia: surowiec słabnie {sum(bool(d['surowiec']) for d in spolki)}, mało gotówki "
          f"{sum(d['zapas'] is not None and d['zapas'] < MIN_ZAPAS for d in spolki)}, niepełne dane {sum(d['niepelne'] for d in spolki)}, "
          f"stary raport {sum(d['stary_raport'] for d in spolki)}, bez daty raportu {sum(not d['okres'] for d in spolki)}")
    for b in bledy[:15]:
        print("Uwaga:", b[:200])


if __name__ == "__main__":
    main()
