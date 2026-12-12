# Stack-codes matrix — daily-diff automation

Two-way join of Tao optimization constants ↔ Palomar registry ↔ Formal
Conjectures (fc), plus prize layer. See `SUMMARY.md` for the 2026-12-11
scan (139 Tao constants, 2,559 Palomar entries, 68 locks that day,
1 matched to Tao) and `RESTACK-RECURSE.md` for the code-stack doctrine.

## Daily diff (runnable)

`daily_diff.py` is stdlib-only Python 3.10+, no credentials. It fetches

1. Palomar RSS feed — https://data.palomar-registry.org/feed.xml
2. Tao "Recent progress" — https://teorth.github.io/optimizationproblems/
3. fc `formal_proof` links — from a **local sparse checkout** passed as
   `--fc-dir`. The script itself never clones and never calls the GitHub
   API (flagged clone/API route avoided); without `--fc-dir` the fc
   section reports `not_configured` instead of failing.

and diffs them against `matrix.csv` (+ optional previous `--state`),
emitting Markdown + JSON: new locks in the window, locks matched to Tao
constants (exact ID already in matrix, or *potential* match via an Erdős
number in the title — labelled as such, never forced), unmatched locks,
Tao recent-progress entries, fc `formal_proof` ID/count changes, prize
changes vs. previous state, and the MSC/arXiv code stack of every
matched constant.

Note: feed `pubDate` is the registration **or update** date, so a window
can contain older IDs with a new version; `version` is reported per lock.

```bash
cd research/stack-codes-matrix

# live, today (UTC), Markdown to stdout
python3 daily_diff.py

# a specific day, wider window, JSON + state for tomorrow's prize/Tao diff
python3 daily_diff.py --date 2026-12-11 --window-days 2 \
  --out-md diff.md --out-json diff.json \
  --state state.json --write-state state.json

# with fc formal_proof diff (sparse checkout, ErdosProblems only)
git clone --depth 1 --filter=blob:none --sparse \
  https://github.com/google-deepmind/formal-conjectures /tmp/fc
git -C /tmp/fc sparse-checkout set FormalConjectures/ErdosProblems
python3 daily_diff.py --fc-dir /tmp/fc

# refresh the matrix itself first (needs Tao constants + fc + prize yaml;
# see build_matrix.py header), then diff
REFRESH=1 python3 build_matrix.py && python3 daily_diff.py
```

Exit codes: `0` report produced (a failed source is listed under
"Source errors" and the rest still reports); `2` with `--strict` if any
source failed, or on bad arguments. The script writes only to explicit
`--out-*` / `--write-state` paths. It never submits to Palomar, posts
upstream, or moves money.

## Tests (offline fixtures)

```bash
python3 -m unittest discover -s research/stack-codes-matrix/tests -v
```

Fixtures in `tests/fixtures/` (feed XML, Tao HTML, matrix/prizes CSV, a
mini fc tree) cover parsers, exact vs. potential matching, code stacks,
fc ID/count changes, prize + Tao state diffs, Markdown sections, and the
CLI end-to-end including `--strict` failure. No network in tests.

## GitHub Actions

`.github/workflows/stack-codes-daily-diff.yml` is **manual
`workflow_dispatch` only** — there is intentionally no schedule/cron.
Enabling a schedule needs Sven's explicit approval; until then, run it
from the Actions tab (optional date / window-days inputs). It runs the
offline tests, sparse-checks-out fc `ErdosProblems`, runs the live diff,
writes the report to the job summary, and uploads Markdown/JSON/state as
an artifact. Permissions are `contents: read`; nothing is committed back.

## Files

| File | What |
|---|---|
| `build_matrix.py` | rebuild `matrix.csv/json` from live Tao + Palomar API + fc |
| `daily_diff.py` | daily diff automation (this README) |
| `matrix.csv` / `matrix.json` | 139-row join + stats |
| `prizes.csv` | prize ledger with claim rules |
| `today_unmatched.json` | 2026-12-11 locks with no Tao match |
| `tests/` | offline tests + fixtures |
