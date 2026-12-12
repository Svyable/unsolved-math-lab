#!/usr/bin/env bash
# Core Lean 4.36.0, no Mathlib, clean isolated proof compilation.
set -euo pipefail
LEANBIN="${LEANBIN:-$(elan which lean)}"
DIR="$(mktemp -d)"
trap 'rm -rf "$DIR"' EXIT
"$LEANBIN" -DwarningAsError=true -o "$DIR/Window.olean" research/erdos650-3N-fingerprint/Window.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true -o "$DIR/Fingerprint.olean" research/erdos650-3N-fingerprint/Fingerprint.lean
LEAN_PATH="$DIR" "$LEANBIN" -DwarningAsError=true research/erdos650-3N-nine-multiple/Nine.lean
