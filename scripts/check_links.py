#!/usr/bin/env python3
"""Validate internal links/anchors in docs/ HTML. External links skipped."""
import pathlib, re, sys
root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "docs")
errors = []
ids = {}
for f in root.rglob("*.html"):
    ids[f] = set(re.findall(r'id="([^"]+)"', f.read_text(errors="ignore")))
for f in root.rglob("*.html"):
    text = f.read_text(errors="ignore")
    for href in re.findall(r'(?:href|src)="([^"]+)"', text):
        if href.startswith(("http://", "https://", "mailto:", "data:")):
            continue
        target, _, frag = href.partition("#")
        dest = f if not target else (root / target.lstrip("/").removeprefix("unsolved-math-lab/") if target.startswith("/") else f.parent / target)
        dest = dest.resolve() if not str(dest).startswith(str(root.resolve())) else dest
        # normalize relative to root for existence check
        cand = pathlib.Path(dest)
        if target and not cand.exists():
            errors.append(f"{f}: missing {href}")
        elif frag and cand.suffix == ".html" and cand in ids and frag not in ids[cand]:
            errors.append(f"{f}: missing anchor {href}")
if errors:
    print("\n".join(errors)); sys.exit(1)
print(f"link check OK: {len(ids)} html files")
