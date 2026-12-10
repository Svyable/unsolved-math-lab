#!/bin/sh
# Known fixtures only; no executable input from a dossier.
set -eu
root=${1:-}
case "$root" in
  ""|/*) ;;
  *) root="$PWD/$root" ;;
esac
cd "$(dirname "$0")"
root=${root:-../deepmind-wide-sweep}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
python3 review.py candidates.json --root "$root" > "$tmp/status"
python3 "$root/verify_witnesses.py" > "$tmp/witnesses"
diff -u "$root/witnesses.json" "$tmp/witnesses"
lean_bin=${LEAN_BIN:-lean}
v=$("$lean_bin" --version)
case "$v" in
  *"version 4.35.0-rc2,"*) ;;
  *) printf '%s\n' "Expected Lean 4.35.0-rc2, got: $v" >&2; exit 2 ;;
esac
"$lean_bin" "$root/WideSweepCertificates.lean" > "$tmp/lean"
diff -u expected-axioms.txt "$tmp/lean"
cat "$tmp/status"
printf '%s\n' "Pinned graph replay and Lean axiom snapshot match. No publication action taken." >&2
