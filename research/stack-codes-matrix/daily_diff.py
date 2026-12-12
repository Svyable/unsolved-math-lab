#!/usr/bin/env python3
"""Daily diff for the stack-codes matrix (stdlib only, no credentials).

Fetches three public sources and diffs them against ``matrix.csv`` (and an
optional previous ``--state`` snapshot):

1. Palomar RSS feed      https://data.palomar-registry.org/feed.xml
2. Tao optimization constants, "Recent progress" section
                         https://teorth.github.io/optimizationproblems/
3. Formal Conjectures ``formal_proof`` links, from a *local* sparse checkout
   passed with ``--fc-dir`` (no clone/API call is made by this script; the
   GitHub Actions workflow sparse-checks-out only
   ``FormalConjectures/ErdosProblems``). Without ``--fc-dir`` the fc section
   is reported as ``not_configured`` instead of failing.

Output: human Markdown (stdout or ``--out-md``) + machine JSON
(``--out-json``): new locks in the date window, locks matched to Tao
constants (exact ID in matrix, or potential match via Erdos number in the
title), unmatched locks, Tao recent-progress entries, fc formal_proof
changes, prize changes vs. the previous state, and the MSC/arXiv code
stack of every matched constant.

Offline / reproducible runs: ``--feed-file``, ``--tao-file``, ``--matrix``,
``--prizes`` and ``--fc-dir`` point at fixtures (see tests/).

Usage:
    python3 daily_diff.py                      # today (UTC), live sources
    python3 daily_diff.py 2026-12-11           # positional date (legacy)
    python3 daily_diff.py --date 2026-12-11 --window-days 2 \
        --fc-dir /path/to/formal-conjectures \
        --state state.json --write-state state.json \
        --out-md diff.md --out-json diff.json

Exit codes: 0 = report produced (partial source failures are listed in the
report); 2 = a required source failed under ``--strict``, or bad arguments.
This script never submits, posts, or writes anywhere except the explicit
``--out-*`` / ``--write-state`` paths.
"""
from __future__ import annotations

import argparse
import csv
import datetime as dt
import email.utils
import hashlib
import html as html_mod
import json
import re
import sys
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
FEED_URL = "https://data.palomar-registry.org/feed.xml"
TAO_URL = "https://teorth.github.io/optimizationproblems/"
PALOMAR_RE = re.compile(r"PALOMAR-\d{4}-\d{2}-\d{2}-\d{6}")
ERDOS_TITLE_RE = re.compile(r"Erd[őo]s (?:Problem )?#?(\d+)", re.I)
USER_AGENT = "stack-codes-matrix/2.0 (+https://github.com/Svyable/unsolved-math-lab)"


def fetch_text(url: str, timeout: int = 60) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", "replace")


def load_source(file_arg: str | None, url: str) -> str:
    if file_arg:
        return Path(file_arg).read_text(encoding="utf-8", errors="replace")
    return fetch_text(url)


def parse_feed(xml_text: str) -> list[dict]:
    """Palomar RSS -> [{id, title, date, link, version}] (feed order)."""
    root = ET.fromstring(xml_text)
    items = []
    for item in root.findall("./channel/item"):
        link = (item.findtext("link") or "").strip()
        m = PALOMAR_RE.search(link) or PALOMAR_RE.search(item.findtext("guid") or "")
        if not m:
            continue
        pub = item.findtext("pubDate") or ""
        try:
            date = email.utils.parsedate_to_datetime(pub).date().isoformat()
        except (TypeError, ValueError):
            date = ""
        vm = re.search(r"[?&]version=(\d+)", link)
        items.append({
            "id": m.group(0),
            "title": (item.findtext("title") or "").strip(),
            "date": date,
            "link": link,
            "version": int(vm.group(1)) if vm else None,
        })
    return items


def _strip_tags(fragment: str) -> str:
    text = re.sub(r"<[^>]+>", " ", fragment)
    return re.sub(r"\s+", " ", html_mod.unescape(text)).strip()


def parse_tao_recent(html_text: str) -> list[dict]:
    """Tao index -> Recent-progress entries [{constant,date,text,hash,palomar_ids}]."""
    start = html_text.find('id="recent-progress"')
    if start == -1:
        start = html_text.lower().find("recent progress")
    if start == -1:
        return []
    section = html_text[start:]
    nxt = section.find("<h2", 10)
    if nxt != -1:
        section = section[:nxt]
    entries = []
    for li in re.findall(r"<li>(.*?)</li>", section, re.S):
        cm = re.search(r"constants/([0-9]+[a-z]?)\.html", li)
        text = _strip_tags(li)
        dm = re.search(r"\b(\d{1,2}) (Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec) (\d{4})\b", text)
        date = ""
        if dm:
            try:
                date = dt.datetime.strptime(
                    f"{dm.group(1)} {dm.group(2)} {dm.group(3)}", "%d %b %Y").date().isoformat()
            except ValueError:
                date = ""
        entries.append({
            "constant": "C" + cm.group(1) if cm else "",
            "date": date,
            "text": text[:500],
            "hash": hashlib.sha256(text.encode()).hexdigest()[:16],
            "palomar_ids": sorted(set(PALOMAR_RE.findall(li))),
        })
    return entries


def load_matrix(path: Path) -> list[dict]:
    with path.open(newline="", encoding="utf-8") as fh:
        return list(csv.DictReader(fh))


def load_prizes(path: Path) -> list[dict]:
    if not path.exists():
        return []
    with path.open(newline="", encoding="utf-8") as fh:
        return list(csv.DictReader(fh))


def scan_fc(fc_dir: Path) -> dict:
    """Local fc checkout -> {erdos: {formal_proof_count, palomar_ids}}. Reads only."""
    candidates = [fc_dir / "FormalConjectures" / "ErdosProblems",
                  fc_dir / "ErdosProblems", fc_dir]
    erdos_dir = next((c for c in candidates if c.is_dir() and any(c.glob("*.lean"))), None)
    if erdos_dir is None:
        raise FileNotFoundError(f"no ErdosProblems/*.lean under {fc_dir}")
    out = {}
    for f in sorted(erdos_dir.glob("*.lean")):
        text = f.read_text(encoding="utf-8", errors="replace")
        ids = sorted({pid for line in text.splitlines() if "formal_proof" in line
                      for pid in PALOMAR_RE.findall(line)})
        out[f.stem] = {"formal_proof_count": text.count("formal_proof"),
                       "palomar_ids": ids}
    return out


def split_ids(cell: str | None) -> list[str]:
    return [p for p in (cell or "").split(";") if p]


def build_report(*, target_date, window_days, feed_items, tao_entries, matrix,
                 prizes, fc, prev_state, errors) -> dict:
    end = dt.date.fromisoformat(target_date)
    start = end - dt.timedelta(days=window_days - 1)

    def in_window(d):
        return bool(d) and start.isoformat() <= d <= end.isoformat()

    by_constant = {r["constant"]: r for r in matrix if r.get("constant")}
    known_ids: dict[str, list[str]] = {}
    erdos_to_constants: dict[str, list[str]] = {}
    for r in matrix:
        for pid in split_ids(r.get("palomar_exact")) + split_ids(r.get("palomar_via_erdos")):
            known_ids.setdefault(pid, []).append(r["constant"])
        for n in split_ids(r.get("erdos")):
            erdos_to_constants.setdefault(n, []).append(r["constant"])

    def stack(constants):
        return [{"constant": c,
                 "codes": split_ids(by_constant[c].get("codes_msc_arxiv")),
                 "erdos": split_ids(by_constant[c].get("erdos")),
                 "prize_erdos": by_constant[c].get("prize_erdos", "")}
                for c in constants if c in by_constant]

    locks, matched, unmatched = [], [], []
    for item in feed_items:
        if not in_window(item["date"]):
            continue
        entry = dict(item)
        if item["id"] in known_ids:
            entry["match"] = {"type": "exact-id-in-matrix",
                              "constants": stack(known_ids[item["id"]])}
            matched.append(entry)
        else:
            nums = ERDOS_TITLE_RE.findall(item["title"])
            constants = sorted({c for n in nums for c in erdos_to_constants.get(n, [])})
            if constants:
                entry["match"] = {"type": "potential-via-erdos-number",
                                  "erdos": nums, "constants": stack(constants)}
                matched.append(entry)
            else:
                entry["match"] = {"type": "unmatched"}
                unmatched.append(entry)
        locks.append(entry)
    new_locks = [e for e in locks if e["id"] not in known_ids]

    tao_window = [e for e in tao_entries if in_window(e["date"])]
    prev_hashes = set((prev_state or {}).get("tao_recent_hashes", []))
    tao_new = [e for e in tao_entries if prev_state and e["hash"] not in prev_hashes]
    seen = set()
    for e in tao_window + tao_new:
        if id(e) in seen:
            continue
        seen.add(id(e))
        e["in_matrix"] = e["constant"] in by_constant
        e["code_stack"] = stack([e["constant"]]) if e["in_matrix"] else []

    fc_section = {"status": "not_configured",
                  "note": "pass --fc-dir <sparse fc checkout> to diff formal_proof links"}
    if fc is not None:
        fc_ids = sorted({pid for v in fc.values() for pid in v["palomar_ids"]})
        fc_section = {
            "status": "ok",
            "erdos_files": len(fc),
            "files_with_formal_proof": sum(1 for v in fc.values() if v["formal_proof_count"]),
            "formal_proof_palomar_ids": fc_ids,
            "ids_not_in_matrix": [p for p in fc_ids if p not in known_ids],
            "count_changes_vs_matrix": [
                {"erdos": n, "fc_formal_proof_count": fc[n]["formal_proof_count"],
                 "matrix_fc_formal_proof_count": int(by_constant[c].get("fc_formal_proof_count") or 0),
                 "constant": c}
                for n, constants in sorted(erdos_to_constants.items()) if n in fc
                for c in constants
                if int(by_constant[c].get("fc_formal_proof_count") or 0) != fc[n]["formal_proof_count"]
            ],
        }

    prize_snapshot = {r["constant"]: r.get("prize_erdos", "") for r in matrix
                      if r.get("prize_erdos")}
    prize_ledger = {r.get("problem", ""): r.get("prize", "") for r in prizes}
    prev_prizes = (prev_state or {}).get("prize_snapshot")
    if prev_prizes is None:
        prize_changes = {"status": "baseline (no previous state; run with --write-state)",
                         "matrix_prize_rows": prize_snapshot, "ledger": prize_ledger}
    else:
        changed = {c: {"was": prev_prizes.get(c, ""), "now": v}
                   for c, v in prize_snapshot.items() if prev_prizes.get(c, "") != v}
        changed.update({c: {"was": v, "now": ""} for c, v in prev_prizes.items()
                        if c not in prize_snapshot})
        prize_changes = {"status": "diffed", "changed": changed, "ledger": prize_ledger}

    return {
        "date": target_date, "window_start": start.isoformat(), "window_days": window_days,
        "generated_at": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
        "errors": errors,
        "summary": {
            "locks_in_window": len(locks),
            "new_locks_not_in_matrix": len(new_locks),
            "matched_to_tao": len(matched),
            "unmatched": len(unmatched),
            "tao_recent_in_window": len(tao_window),
            "tao_recent_new_vs_state": len(tao_new) if prev_state else None,
            "fc_status": fc_section["status"],
            "matrix_rows": len(matrix),
        },
        "new_locks": new_locks,
        "matched_locks": matched,
        "unmatched_locks": unmatched,
        "tao_recent_in_window": tao_window,
        "tao_recent_new_vs_state": tao_new,
        "fc": fc_section,
        "prizes": prize_changes,
        "code_stacks": {c["constant"]: c for e in matched
                        for c in e["match"].get("constants", [])},
        "_state": {
            "date": target_date,
            "tao_recent_hashes": [e["hash"] for e in tao_entries],
            "prize_snapshot": prize_snapshot,
            "known_palomar_ids_in_feed": sorted({i["id"] for i in feed_items}),
        },
    }


def render_markdown(report: dict) -> str:
    s = report["summary"]
    lines = [f"# Stack-codes daily diff — {report['date']}", "",
             f"Window {report['window_start']}..{report['date']} "
             f"({report['window_days']}d) · generated {report['generated_at']} · "
             f"matrix rows {s['matrix_rows']}", "",
             f"- Palomar locks in window: **{s['locks_in_window']}** "
             f"(new vs matrix: {s['new_locks_not_in_matrix']}, "
             f"matched to Tao: {s['matched_to_tao']}, unmatched: {s['unmatched']})",
             f"- Tao recent-progress entries in window: **{s['tao_recent_in_window']}**"
             + (f" (new vs previous state: {s['tao_recent_new_vs_state']})"
                if s["tao_recent_new_vs_state"] is not None else " (no previous state)"),
             f"- fc formal_proof scan: **{s['fc_status']}**"]
    if report["errors"]:
        lines += ["", "## Source errors (partial report)"] + [f"- {e}" for e in report["errors"]]

    def lock_line(e):
        m = e["match"]
        suffix = ""
        if m.get("constants"):
            suffix = " → " + ", ".join(
                f"{c['constant']} [{';'.join(c['codes']) or 'no codes'}]"
                + (f" prize {c['prize_erdos']}" if c["prize_erdos"] else "")
                for c in m["constants"]) + f" ({m['type']})"
        return f"- `{e['id']}` {e['date']} {e['title'][:140]}{suffix}"

    lines += ["", "## New locks (not in matrix.csv)"]
    lines += [lock_line(e) for e in report["new_locks"]] or ["- none"]
    lines += ["", "## Matched locks (Tao constant / code stack)"]
    lines += [lock_line(e) for e in report["matched_locks"]] or ["- none"]
    lines += ["", "## Unmatched locks"]
    lines += [lock_line(e) for e in report["unmatched_locks"]] or ["- none"]
    lines += ["", "## Tao recent progress (window)"]
    lines += [f"- {e['date']} **{e['constant'] or '?'}**"
              f"{' (in matrix)' if e.get('in_matrix') else ''}: {e['text'][:220]}"
              for e in report["tao_recent_in_window"]] or ["- none"]
    fc = report["fc"]
    lines += ["", "## Formal Conjectures formal_proof links"]
    if fc["status"] == "ok":
        lines += [f"- fc Erdos files {fc['erdos_files']}, with formal_proof "
                  f"{fc['files_with_formal_proof']}, Palomar IDs in formal_proof lines "
                  f"{len(fc['formal_proof_palomar_ids'])}",
                  f"- IDs not in matrix: {', '.join(fc['ids_not_in_matrix']) or 'none'}",
                  f"- formal_proof count changes vs matrix: {len(fc['count_changes_vs_matrix'])}"]
        lines += [f"  - Erdos {c['erdos']} ({c['constant']}): matrix "
                  f"{c['matrix_fc_formal_proof_count']} → fc {c['fc_formal_proof_count']}"
                  for c in fc["count_changes_vs_matrix"]]
    else:
        lines.append(f"- not configured: {fc['note']}")
    prizes = report["prizes"]
    lines += ["", "## Prizes", f"- {prizes['status']}"]
    if prizes.get("changed"):
        lines += [f"- {c}: {v['was'] or '∅'} → {v['now'] or '∅'}"
                  for c, v in sorted(prizes["changed"].items())]
    elif prizes["status"] == "diffed":
        lines.append("- no matrix prize changes vs previous state")
    if report["code_stacks"]:
        lines += ["", "## Code stacks touched"]
        lines += [f"- **{c}**: {';'.join(v['codes']) or 'no codes'}"
                  f" (Erdos {';'.join(v['erdos']) or '—'}"
                  f"{', prize ' + v['prize_erdos'] if v['prize_erdos'] else ''})"
                  for c, v in sorted(report["code_stacks"].items())]
    lines.append("")
    return "\n".join(lines)


def main(argv=None) -> int:
    p = argparse.ArgumentParser(description="Stack-codes daily diff")
    p.add_argument("date_pos", nargs="?", help="legacy positional YYYY-MM-DD")
    p.add_argument("--date", help="target date YYYY-MM-DD (default: today UTC)")
    p.add_argument("--window-days", type=int, default=1)
    p.add_argument("--matrix", default=str(HERE / "matrix.csv"))
    p.add_argument("--prizes", default=str(HERE / "prizes.csv"))
    p.add_argument("--feed-url", default=FEED_URL)
    p.add_argument("--feed-file", help="read Palomar feed XML from file")
    p.add_argument("--tao-url", default=TAO_URL)
    p.add_argument("--tao-file", help="read Tao index HTML from file")
    p.add_argument("--fc-dir", help="local (sparse) formal-conjectures checkout")
    p.add_argument("--state", help="previous state JSON (from --write-state)")
    p.add_argument("--write-state", help="write state snapshot JSON for next run")
    p.add_argument("--out-md", help="write Markdown report here (default stdout)")
    p.add_argument("--out-json", help="write JSON report here")
    p.add_argument("--strict", action="store_true",
                   help="exit 2 if any source fails (default partial report, exit 0)")
    args = p.parse_args(argv)

    target = args.date or args.date_pos or dt.datetime.now(dt.timezone.utc).date().isoformat()
    try:
        dt.date.fromisoformat(target)
    except ValueError:
        p.error(f"bad date {target!r}, want YYYY-MM-DD")
    if args.window_days < 1:
        p.error("--window-days must be >= 1")

    errors, feed_items, tao_entries, fc = [], [], [], None
    try:
        feed_items = parse_feed(load_source(args.feed_file, args.feed_url))
    except Exception as exc:
        errors.append(f"palomar feed: {exc!r}")
    try:
        tao_entries = parse_tao_recent(load_source(args.tao_file, args.tao_url))
    except Exception as exc:
        errors.append(f"tao recent progress: {exc!r}")
    if args.fc_dir:
        try:
            fc = scan_fc(Path(args.fc_dir))
        except Exception as exc:
            errors.append(f"fc scan: {exc!r}")

    prev_state = None
    if args.state and Path(args.state).exists():
        prev_state = json.loads(Path(args.state).read_text(encoding="utf-8"))

    report = build_report(
        target_date=target, window_days=args.window_days, feed_items=feed_items,
        tao_entries=tao_entries, matrix=load_matrix(Path(args.matrix)),
        prizes=load_prizes(Path(args.prizes)), fc=fc,
        prev_state=prev_state, errors=errors)

    markdown = render_markdown(report)
    if args.out_md:
        Path(args.out_md).write_text(markdown, encoding="utf-8")
    else:
        print(markdown)
    if args.out_json:
        Path(args.out_json).write_text(json.dumps(report, indent=1), encoding="utf-8")
    if args.write_state:
        Path(args.write_state).write_text(json.dumps(report["_state"], indent=1),
                                          encoding="utf-8")
    if errors and args.strict:
        print(f"strict: {len(errors)} source error(s)", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
