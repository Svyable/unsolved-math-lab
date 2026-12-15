#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
proof_dir=research/erdos-650-balanced-singles
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
lean --version | grep -F 'version 4.33.1,'
git rev-parse HEAD
for module in BalancedSingles MultiCorner; do
  source_file="$proof_dir/$module.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$source_file"; then exit 1; fi
  sha256sum "$source_file"
  lean -j1 -M2048 -DwarningAsError=true -o "$build_dir/$module.olean" "$source_file" > "$build_dir/$module.log"
  lean -j1 -M2048 -DwarningAsError=true "$source_file" > "$build_dir/$module.repeat.log"
  diff -u "$build_dir/$module.log" "$build_dir/$module.repeat.log"
  cat "$build_dir/$module.log"
done
python3 "$proof_dir/audit.py" "$build_dir/BalancedSingles.log" "$build_dir/MultiCorner.log"
python3 "$proof_dir/check.py"
python3 -O "$proof_dir/check.py"
