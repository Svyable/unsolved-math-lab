#!/usr/bin/env python3
"""Two-way join: Tao optimization constants <-> Palomar registry <-> Formal Conjectures.
Fetches live: teorth/optimizationproblems constants, Palomar API (all entries),
fc sparse clone assumed at /tmp/fc (or FC_DIR). Writes matrix.csv/json + SUMMARY.md.
"""
import csv, json, os, re, subprocess, sys, urllib.request, urllib.parse
from pathlib import Path

OUT = Path(__file__).parent
TAO_DIR = Path(os.environ.get("TAO_DIR", "/tmp/optprob/constants"))
FC_DIR = Path(os.environ.get("FC_DIR", "/tmp/fc/FormalConjectures"))

def fetch_palomar():
    cache = OUT / "palomar_cache.json"
    if cache.exists() and not os.environ.get("REFRESH"):
        return json.loads(cache.read_text())
    entries, cursor = [], None
    while True:
        q = {"order": "registered"}
        if cursor: q["cursor"] = cursor
        url = "https://data.palomar-registry.org/api/v1/results?" + urllib.parse.urlencode(q)
        req = urllib.request.Request(url, headers={"User-Agent": "stack-codes-matrix/1.0"})
        with urllib.request.urlopen(req, timeout=60) as r:
            data = json.load(r)
        entries += data["entries"]
        cursor = data.get("next")
        print(f"palomar {len(entries)}/{data['totals']['results']}", file=sys.stderr)
        if not cursor: break
    cache.write_text(json.dumps(entries))
    return entries

def parse_tao():
    rows = []
    for f in sorted(TAO_DIR.glob("*.md")):
        text = f.read_text(errors="replace")
        title = re.search(r"^# (.+)", text, re.M)
        erdos = sorted(set(re.findall(r"erdosproblems\.com/(\d+)", text)) |
                       set(re.findall(r"Erd[őo]s problem #?(\d+)", text)) |
                       set(re.findall(r"\bErdos(\d+)\.", text)))
        palomar = sorted(set(re.findall(r"PALOMAR-\d{4}-\d{2}-\d{2}-\d{6}", text)))
        rows.append({
            "constant": "C" + f.stem, "title": title.group(1).strip() if title else f.stem,
            "erdos": erdos, "palomar_ids_prose": palomar,
            "asterisked": bool(re.search(r"\$\*|\}\*|\d\*", text)),
            "lean_mention": "Lean" in text,
            "ai_mention": bool(re.search(r"\b(Claude|GPT|AlphaEvolve|AI-assisted|agent)\b", text)),
            "cert_sha": sorted(set(re.findall(r"SHA-256 `([0-9a-f]{8,})", text)))[:3],
            "text": text,
        })
    return rows

def parse_fc():
    """erdos number -> {theorems with formal_proof, palomar ids in formal_proof}"""
    out = {}
    for f in (FC_DIR / "ErdosProblems").glob("*.lean"):
        text = f.read_text(errors="replace")
        proofs = re.findall(r"formal_proof using [^\n]*?(PALOMAR-\d{4}-\d{2}-\d{2}-\d{6})?", text)
        thms = re.findall(r"theorem (\w+)", text)
        out[f.stem] = {"theorems": thms, "formal_proof_count": len(proofs),
                       "palomar_ids": sorted(set(p for p in proofs if p))}
    opt = FC_DIR / "OptimizationConstants"
    opt_files = [f.stem for f in opt.glob("*.lean")] if opt.exists() else []
    return out, opt_files

ERDOS_PRIZES = {}
_p = Path(os.environ.get("ERDOS_YAML", "/tmp/problems.yaml"))
if _p.exists():
    for m in re.finditer(r'- number: "(\d+)"\s+prize: "([^"]*)"', _p.read_text()):
        if m.group(2) not in ("", "none", "None", "no"): ERDOS_PRIZES[m.group(1)] = m.group(2)

def main():
    tao = parse_tao()
    palomar = fetch_palomar()
    fc, fc_opt = parse_fc()
    by_id = {e["id"]: e for e in palomar}
    # Palomar -> erdos number via theorem names ErdosNNN. / title
    def pal_erdos(e):
        nums = set()
        for t in (e.get("formalization") or {}).get("theorem_names") or []:
            m = re.match(r"Erdos(\d+)\.", t)
            if m: nums.add(m.group(1))
        m = re.search(r"Erd[őo]s (?:Problem )?#?(\d+)", e.get("title") or "")
        if m: nums.add(m.group(1))
        return nums
    pal_by_erdos = {}
    for e in palomar:
        for n in pal_erdos(e):
            pal_by_erdos.setdefault(n, []).append(e)

    matrix = []
    matched_palomar_ids = set()
    for r in tao:
        exact = [p for p in r["palomar_ids_prose"] if p in by_id]
        via_erdos = []
        for n in r["erdos"]:
            via_erdos += [e["id"] for e in pal_by_erdos.get(n, [])]
        via_erdos = sorted(set(via_erdos) - set(exact))
        matched_palomar_ids |= set(exact) | set(via_erdos)
        fc_rows = [fc[n] for n in r["erdos"] if n in fc]
        codes, authors, dates = set(), set(), []
        for pid in exact + via_erdos:
            e = by_id[pid]
            c = e.get("classification") or {}
            codes |= set(c.get("arxiv") or []) | set(c.get("msc2020") or [])
            authors |= {a["name"] for a in e.get("authors") or []}
            dates.append((e.get("published_at") or "")[:10])
        prizes = [ERDOS_PRIZES.get(n,"") for n in r["erdos"]]
        matrix.append({
            "prize_erdos": ";".join(p for p in prizes if p),
            "prize_source": "Combinatorics Foundation (Erdos prize, peer-reviewed publication + community acceptance)" if any(prizes) else "",
            "prize_conjectures_io": "dynamic 2.5%->12.5% Alpha treasury over 15d, locked at submission, chat logs required, 0.5 TAO fee" if r["erdos"] else "",
            "constant": r["constant"], "title": r["title"],
            "erdos": ";".join(r["erdos"]),
            "fc_theorems": ";".join(t for fr in fc_rows for t in fr["theorems"][:4]),
            "fc_formal_proof_count": sum(fr["formal_proof_count"] for fr in fc_rows),
            "palomar_exact": ";".join(exact), "palomar_via_erdos": ";".join(via_erdos[:6]),
            "match_type": "exact-id" if exact else ("erdos-number" if via_erdos else ("erdos-only" if r["erdos"] else "unmatched")),
            "codes_msc_arxiv": ";".join(sorted(codes)),
            "authors": ";".join(sorted(authors)[:4]),
            "lock_dates": ";".join(sorted(set(dates))),
            "asterisked": r["asterisked"], "lean_mention": r["lean_mention"],
            "ai_mention": r["ai_mention"], "cert_sha": ";".join(r["cert_sha"]),
        })

    today = [e for e in palomar if (e.get("published_at") or "").startswith("2026-12-11")]
    today_matched = [e for e in today if e["id"] in matched_palomar_ids]
    stats = {
        "tao_constants": len(tao),
        "tao_with_erdos": sum(1 for r in tao if r["erdos"]),
        "tao_exact_palomar_id": sum(1 for m in matrix if m["match_type"] == "exact-id"),
        "tao_via_erdos_number": sum(1 for m in matrix if m["match_type"] == "erdos-number"),
        "tao_erdos_only_no_palomar": sum(1 for m in matrix if m["match_type"] == "erdos-only"),
        "tao_unmatched": sum(1 for m in matrix if m["match_type"] == "unmatched"),
        "palomar_total": len(palomar),
        "palomar_matched_to_tao": len(matched_palomar_ids),
        "palomar_today_2026_12_11": len(today),
        "palomar_today_matched_to_tao": len(today_matched),
        "fc_erdos_files": len(fc),
        "fc_files_with_formal_proof": sum(1 for v in fc.values() if v["formal_proof_count"]),
        "fc_optimization_constants_files": fc_opt,
    }
    with open(OUT / "matrix.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(matrix[0].keys())); w.writeheader(); w.writerows(matrix)
    (OUT / "matrix.json").write_text(json.dumps({"stats": stats, "rows": matrix}, indent=1))
    (OUT / "today_unmatched.json").write_text(json.dumps(
        [{"id": e["id"], "title": e["title"]} for e in today if e["id"] not in matched_palomar_ids], indent=1))
    print(json.dumps(stats, indent=1))

if __name__ == "__main__":
    main()
