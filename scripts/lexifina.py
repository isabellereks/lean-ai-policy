"""Pull Lexifina's fault findings for AI, chip and export law into data/lexifina.json.

Source: github.com/lexifina/lean-us-law (CC0), results/faults.csv and results/states/ca/faults.csv.
    python3 scripts/lexifina.py
"""
import csv, io, json, re, subprocess
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RAW = "https://raw.githubusercontent.com/lexifina/lean-us-law/main/results/"


def fetch(path):
    text = subprocess.run(["curl", "-sfL", RAW + path], check=True, capture_output=True).stdout.decode("utf-8")
    return list(csv.DictReader(io.StringIO(text)))


def num(c, pat):
    m = re.match(pat, c)
    return (int(m.group(1)), float(m.group(2))) if m else None


GROUPS = [
    ("ai-initiative", "National Artificial Intelligence Initiative Act", "15 U.S.C. 9401–9462", "us",
     lambda c: (n := num(c, r"(\d+) U\.S\.C\. (\d+)")) and n[0] == 15 and 9401 <= n[1] <= 9462),
    ("chips", "CHIPS semiconductor incentives", "15 U.S.C. 4651–4659", "us",
     lambda c: (n := num(c, r"(\d+) U\.S\.C\. (\d+)")) and n[0] == 15 and 4651 <= n[1] <= 4659),
    ("ecra", "Export Control Reform Act", "50 U.S.C. 4801–4852", "us",
     lambda c: (n := num(c, r"(\d+) U\.S\.C\. (\d+)")) and n[0] == 50 and 4801 <= n[1] <= 4852),
    ("ear", "Export Administration Regulations (chip export rules)", "15 CFR parts 730–774", "us",
     lambda c: (n := num(c, r"(\d+) CFR (\d+)")) and n[0] == 15 and 730 <= n[1] <= 774),
    ("ca-ai", "California AI statutes", "Bus. & Prof. Code §§ 22757–22757.16", "ca",
     lambda c: re.search(r"Bus\. & Prof\. Code § 22757", c)),
    ("ca-chatbots", "California companion chatbot law (SB 243)", "Bus. & Prof. Code §§ 22601–22606", "ca",
     lambda c: (m := re.search(r"Bus\. & Prof\. Code § (2260\d)", c)) and 22601 <= int(m.group(1)) <= 22606),
]
FAMILY = {"logic": "Logic", "reference": "Broken reference", "wording": "Wording slip", "outdated": "Out of date",
          "numbering": "Numbering", "currency": "Out of date", "text": "Wording slip", "structure": "Numbering"}
RANK = {"logic": 0, "reference": 1, "outdated": 2, "currency": 2, "wording": 3, "text": 3}


def main():
    rows = {"us": fetch("faults.csv"), "ca": fetch("states/ca/faults.csv")}
    out = []
    for gid, name, scope, src, match in GROUPS:
        rs = [r for r in rows[src] if match(r["citation"]) and r.get("in_force", "true") == "true"]
        # The compiler's bare "So in original" notes duplicate a reading of the same slip; keep the explained one.
        rs = [r for r in rs if not re.match(r"\d* ?So in original", r["explanation"].strip())]
        seen, items = set(), []
        for r in sorted(rs, key=lambda r: (RANK.get(r["family"], 9), r["basis"] != "proved", r["citation"])):
            key = r["explanation"] if "authority cites" in r["explanation"] else (r["citation"], r["explanation"])
            if key in seen:
                continue
            seen.add(key)
            items.append({
                "id": r["id"], "family": FAMILY.get(r["family"], r["family"]), "kind": r["kind"],
                "proved": r["basis"] == "proved", "citation": r["citation"], "url": r["official_url"],
                "explanation": r["explanation"].strip(), "leanDecl": r["lean_decl"],
            })
        out.append({"id": gid, "name": name, "scope": scope, "total": len(items),
                    "byFamily": dict(Counter(i["family"] for i in items)), "items": items})
    data = {"source": "https://github.com/lexifina/lean-us-law", "explorer": "https://lexifina.com/watch/us-law-errors",
            "license": "CC0 1.0", "groups": out}
    (ROOT / "data/lexifina.json").write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n")
    for g in out:
        print(g["name"], g["total"], g["byFamily"])


main()
