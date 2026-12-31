# -*- coding: utf-8 -*-
"""Szybkie odświeżenie kursów w trakcie sesji, bez pełnego skanu. Yahoo podaje Oslo z opóźnieniem ok. 15 minut.

Zmienia tylko kurs, zmianę dnia i datę w ostatnim raporcie (dane/www/dane.json). Oceny, wskaźniki i historia testu zostają z pełnego skanu.
"""
import os
from datetime import datetime, timezone
from zoneinfo import ZoneInfo

import akcje_skaner as a

OSLO, MIN_KURSOW = ZoneInfo("Europe/Oslo"), 20


def odswiez(raport, lista, teraz):
    """Wpisuje dzisiejsze kursy. Spółki bez transakcji dziś zostają bez zmian. Zwraca liczbę odświeżonych."""
    dzis, n, ostatni = str(teraz.astimezone(OSLO).date()), 0, 0
    for d in raport["spolki"]:
        q = lista.get(d["sym"]) or {}
        kurs, zmiana, czas = a.liczba(q.get("regularMarketPrice")), a.liczba(q.get("regularMarketChangePercent"), 2), q.get("regularMarketTime")
        if not kurs or kurs <= 0 or zmiana is None or not czas or q.get("currency", "NOK") != "NOK":
            continue
        if str(datetime.fromtimestamp(czas, OSLO).date()) != dzis:
            continue
        d["kurs"], d["d1"], d["data"] = kurs, zmiana, dzis
        n, ostatni = n + 1, max(ostatni, czas)
    nowe = {d["sym"]: d["kurs"] for d in raport["spolki"] if d["data"] == dzis}
    if n >= MIN_KURSOW:  # przebieg dnia do wykresu „1 dzień”: zapisuje się tylko zmiana kursu
        dz, g = raport.get("dzien") or {}, datetime.fromtimestamp(ostatni, OSLO).strftime("%H:%M")
        if dz.get("d") != dzis:
            dz = raport["dzien"] = {"d": dzis, "t": [], "k": {}}
        if not dz["t"] or g > dz["t"][-1]:
            dz["t"].append(g)
            for s, kurs in nowe.items():
                p = dz["k"].setdefault(s, [])
                if not p or p[-1][1] != kurs:
                    p.append([len(dz["t"]) - 1, kurs])
    for x in raport.get("nowe") or []:  # tabela debiutów ma własny kurs i zmianę od debiutu
        if x.get("sym") in nowe and x.get("kurs"):
            if x.get("zmiana") is not None:
                x["zmiana"] = a.liczba(((1 + x["zmiana"] / 100) * nowe[x["sym"]] / x["kurs"] - 1) * 100, 2)
            x["kurs"] = nowe[x["sym"]]
    if n >= MIN_KURSOW:
        raport["kursy"] = {"czas": datetime.fromtimestamp(ostatni, timezone.utc).isoformat(), "ile": n, "pobrano": teraz.isoformat()}
    return n


def main():
    plik = a.WWW / "dane.json"
    raport = a.wczytaj("www/dane.json", None)
    n = 0
    if raport:
        if raport.get("dyw_dzien") != str(datetime.now(OSLO).date()):  # raz dziennie, zwykle z pamięci
            try:
                print(f"Terminy dywidend: {a.dodaj_dywidendy(raport, limit=300)} spółek")
            except Exception as ex:
                print(f"Terminy dywidend się nie udały: {type(ex).__name__}: {ex}")
        elif not raport.get("wyplaty_dzien"):  # brakuje tylko wtedy, gdy ostatni skan jej nie pobrał
            try:
                print(f"Historia dywidend: {a.dodaj_wyplaty(raport)} spółek")
            except Exception as ex:
                print(f"Historia dywidend się nie udała: {type(ex).__name__}: {ex}")
        n = odswiez(raport, a.lista_yahoo(), datetime.now(timezone.utc))
        if n >= MIN_KURSOW:
            a.zapisz(plik, raport)
    print(f"Dzisiejsze kursy: {n} spółek" + ("" if n >= MIN_KURSOW else ", za mało, strona bez zmian"))
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
            f.write(f"zmiana={'tak' if n >= MIN_KURSOW else 'nie'}\n")


if __name__ == "__main__":
    main()
