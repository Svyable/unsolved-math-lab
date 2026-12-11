#!/usr/bin/env python3
"""Daily diff: Palomar feed today + Tao recent progress + fc formal_proof count.
Usage: REFRESH=1 python3 build_matrix.py && python3 daily_diff.py [YYYY-MM-DD]
Prints new Palomar locks, which match Tao constants, and unmatched titles."""
import json, sys, urllib.request, xml.etree.ElementTree as ET
from pathlib import Path
date = sys.argv[1] if len(sys.argv) > 1 else "2026-12-11"
req = urllib.request.Request("https://data.palomar-registry.org/feed.xml",
                             headers={"User-Agent": "stack-codes-matrix/1.0"})
items = ET.fromstring(urllib.request.urlopen(req, timeout=60).read()).findall("./channel/item")
matrix = json.loads((Path(__file__).parent / "matrix.json").read_text())
matched = set()
for r in matrix["rows"]:
    matched |= {p for p in (r["palomar_exact"] + ";" + r["palomar_via_erdos"]).split(";") if p}
today = []
for i in items:
    pub = i.findtext("pubDate") or ""
    # feed pubDate like 'Fri, 11 Dec 2026 ...'
    import email.utils, datetime
    try: d = email.utils.parsedate_to_datetime(pub).date().isoformat()
    except Exception: d = ""
    if d == date:
        link = i.findtext("link") or ""
        pid = link.split("id=")[-1].split("&")[0]
        today.append((pid, i.findtext("title") or ""))
print(f"{date}: {len(today)} locks in feed window; matched to Tao: "
      f"{[p for p,_ in today if p in matched]}")
for pid, t in today:
    if pid not in matched:
        print("UNMATCHED", pid, t[:120])
