# -*- coding: utf-8 -*-
"""Przygotowuje stronę i przechowuje historię między skanami.

Bez sekretu HASLO strona jest publiczna i nie zawiera "Moich akcji".
Z sekretem HASLO raport i historia są szyfrowane (PBKDF2-SHA256 + AES-256-GCM).

python szyfr.py wczytaj   wczytuje historię z poprzedniego skanu (stan.bin -> dane/)
python szyfr.py zapisz    tworzy strona/ (raport) i stan.bin (historia)
"""
import gzip
import hashlib
import io
import json
import os
import re
import sys
import tarfile
from pathlib import Path

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC

ITERACJE = 600_000
DANE, STRONA, STAN = Path("dane"), Path("strona"), Path("stan.bin")
JAWNY = b"JAWNE1"
HASLO = os.environ.get("HASLO", "").strip()
# zaszyfrowany plik: 16 bajtów soli + 12 bajtów IV + szyfrogram


def klucz(sol):
    if len(HASLO) < 14:
        sys.exit("BŁĄD: hasło w sekrecie HASLO musi mieć co najmniej 14 znaków. Możesz też usunąć ten sekret.")
    return AESGCM(PBKDF2HMAC(algorithm=hashes.SHA256(), length=32, salt=sol, iterations=ITERACJE).derive(HASLO.encode("utf-8")))


def wczytaj():
    DANE.mkdir(exist_ok=True)
    if not STAN.exists() or not STAN.stat().st_size:
        if HASLO:
            klucz(b"0" * 16)  # sprawdza hasło przed długim skanem
        print("Pierwszy skan, zaczynam nową historię")
        return
    b = STAN.read_bytes()
    zaszyfrowany = not b.startswith(JAWNY)
    if zaszyfrowany and not HASLO:
        sys.exit("BŁĄD: historia jest zaszyfrowana, a sekretu HASLO nie ma. Przywróć go albo usuń gałąź 'stan'.")
    if HASLO and not zaszyfrowany:
        klucz(b"0" * 16)
    try:
        tresc = b[len(JAWNY):] if not zaszyfrowany else klucz(b[:16]).decrypt(b[16:28], b[28:], b"stan")
    except InvalidTag:
        sys.exit("BŁĄD: hasło jest inne niż przy poprzednim skanie. Przywróć stare hasło albo usuń gałąź 'stan', "
                 "żeby zacząć historię od nowa.")
    with tarfile.open(fileobj=io.BytesIO(tresc), mode="r:gz") as t:
        t.extractall(DANE, filter="data")
    if zaszyfrowany:
        (DANE / "sol").write_bytes(b[:16])
    print("Historia wczytana")


def portfel(tekst):
    """Sekret PORTFEL: krótko, np. "PUBLI=100, FRO=5@301,50" (liczba akcji i opcjonalnie średnia cena zakupu),
    albo pełna historia {"g": gotówka, "t": [[data, symbol, rodzaj k/s/d/o, liczba, kwota za sztukę], ...]}."""
    if tekst.lstrip().startswith("{"):
        try:
            x = json.loads(tekst)
            t = [{"s": str(s).upper(), "r": r, "n": float(n), "c": float(c), "d": d, "i": "zdalny"} for d, s, r, n, c in x["t"]]
            return {"id": hashlib.sha256(json.dumps(x).encode()).hexdigest()[:12], "pelny": True, "g": float(x.get("g") or 0), "t": t}
        except (ValueError, KeyError, TypeError):
            print("Sekret PORTFEL ma zły format, strona będzie bez portfela")  # bez treści: dziennik jest publiczny
            return None
    poz = [{"s": s.upper(), "r": "k", "n": float(n), "c": float(c.replace(",", ".")) if c else None, "i": "zdalny"}
           for s, n, c in re.findall(r"([A-Za-z0-9]{1,12})\s*=\s*(\d+(?:\.\d+)?)(?:\s*@\s*(\d+(?:[.,]\d+)?))?", tekst)]
    return {"id": hashlib.sha256(json.dumps(poz).encode()).hexdigest()[:12], "t": poz} if poz else None


def zapisz():
    raport = {n: json.loads((DANE / "www" / f"{n}.json").read_text(encoding="utf-8")) for n in ("dane", "wykresy")}
    raport["dane"].pop("portfel", None)
    osobny = DANE / "www" / "dywidendy.json"  # Dywidendy+: duży plik, który telefon pobiera dopiero po otwarciu tej zakładki
    osobny = osobny.read_bytes() if osobny.exists() else None
    if HASLO and (p := portfel(os.environ.get("PORTFEL", ""))):  # portfel trafia tylko do zaszyfrowanych plików
        raport["dane"]["portfel"] = p
    if not HASLO:
        for d in raport["dane"]["spolki"]:  # publiczna strona i publiczna historia nigdy nie pokazują portfela
            d["moja"], d["udzial"] = False, None
    bufor = io.BytesIO()
    with tarfile.open(fileobj=bufor, mode="w:gz") as t:
        for p in sorted(DANE.iterdir()):
            if p.is_file() and p.suffix in (".json", ".sqlite"):
                t.add(p, arcname=p.name)
        for n, x in raport.items():  # ostatni raport, żeby zmiana wyglądu nie wymagała skanu
            b = json.dumps(x, ensure_ascii=False).encode("utf-8")
            w = tarfile.TarInfo(f"www/{n}.json")
            w.size = len(b)
            t.addfile(w, io.BytesIO(b))
        if osobny:
            w = tarfile.TarInfo("www/dywidendy.json")
            w.size = len(osobny)
            t.addfile(w, io.BytesIO(osobny))
    html = Path("strona.html").read_text(encoding="utf-8")
    if html.count("const SZYFR=false") != 1:
        sys.exit("BŁĄD: strona.html ma nieoczekiwaną treść")
    STRONA.mkdir(exist_ok=True)
    if Path("ikona.png").exists():  # ikona na ekranie głównym telefonu
        (STRONA / "ikona.png").write_bytes(Path("ikona.png").read_bytes())

    if not HASLO:
        for n, x in raport.items():
            (STRONA / f"{n}.json").write_text(json.dumps(x, ensure_ascii=False), encoding="utf-8")
        if osobny:
            (STRONA / "dywidendy.json").write_bytes(osobny)
        (STRONA / "index.html").write_text(html, encoding="utf-8")
        STAN.write_bytes(JAWNY + bufor.getvalue())
        print("Strona publiczna gotowa, bez portfela")
        return

    plik_soli = DANE / "sol"
    sol = plik_soli.read_bytes() if plik_soli.exists() else os.urandom(16)
    k = klucz(sol)

    def zaszyfruj(tresc, rodzaj):
        iv = os.urandom(12)
        return sol + iv + k.encrypt(iv, tresc, rodzaj)

    (STRONA / "dane.bin").write_bytes(zaszyfruj(gzip.compress(json.dumps(raport, ensure_ascii=False).encode("utf-8")), b"raport"))
    if osobny:
        (STRONA / "dywidendy.bin").write_bytes(zaszyfruj(gzip.compress(osobny), b"dywidendy"))
    (STRONA / "index.html").write_text(html.replace("const SZYFR=false", "const SZYFR=true"), encoding="utf-8")
    STAN.write_bytes(zaszyfruj(bufor.getvalue(), b"stan"))
    print("Raport i historia zaszyfrowane")


if __name__ == "__main__":
    {"wczytaj": wczytaj, "zapisz": zapisz}[sys.argv[1]]()
