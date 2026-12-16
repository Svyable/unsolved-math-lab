#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474"
mkdir -p .lake/build/lib/lean
: > build.log
for mod in ScalarRepair Incidence SharpBridges WeightMoments RepairGeometry Integration; do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
done
python3 audit.py build.log
python3 replay.py
python3 -O replay.py

python3 constant_wall.py --scan
python3 -O constant_wall.py
