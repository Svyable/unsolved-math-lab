#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
src="$root/research/sidon-three-defect"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src/RoleCut.lean" "$src/HoleRoleBridge.lean" "$src/PositiveHoleBudget.lean" "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD"
for f in RoleCut.lean HoleRoleBridge.lean PositiveHoleBudget.lean; do
  if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' "$f" | grep -v '#print axioms'; then
    echo "forbidden proof path" >&2
    exit 1
  fi
done
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o RoleCut.olean RoleCut.lean | tee role.log
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o HoleRoleBridge.olean HoleRoleBridge.lean | tee bridge.log
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true PositiveHoleBudget.lean | tee budget.log
python3 - <<'PY'
import re
from pathlib import Path
expected={
 'role.log': {'same_parent','same_child','overlap_cross','mutual_overlap_reflected',
 'role_cut_lower','parent_cover','cross_role_saves','full_cost_iff_role_separated',
 'regional_cut','repair_hits','reflected_unique','repair_iff','localized_repair_lower',
 'triangle_sidon','triangle_valid','triangle_no_reflection','triangle_edges'},
 'bridge.log': {'diff_neg_iff','child_iff_diff','parent_iff_sum','diff_repr_unique',
 'cross_role_iff_joint','protected_iff','lift_protected_list','protected_repair_lower',
 'hole_insert_outside','hole_anchor_iff_sum','hole_not_enough','two_protected_control',
 'complete_role_sep_iff_joint_empty','missing_lag_never_child','mem_spectrum',
 'finite_sidon_of_index','homometric_sidon','homometric_diff','homometric_protected_falsifier'},
 'budget.log': {'lag_collision','positive_lag_missing','lag_prune','protected_mass_le_hole_mass',
 'protected_mass_no_reflection','local_defect_budget','fold_witness_sidon','fold_witness_protected',
 'fold_witness_sharp','translated_lag_inj','translated_one_sign_budget','translated_offdiagonal_budget',
 'diagonal_witness_sidon','diagonal_witness_missing','diagonal_witness_protected','diagonal_witness_overload',
 'two_sign_witness_missing','two_sign_witness_protected','two_sign_witness_sharp'}
}
allowed={'propext','Classical.choice','Quot.sound'}
for file,names in expected.items():
    rows=re.findall(r"'SidonRoleCut\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path(file).read_text())
    if len(rows)!=len(names) or {k for k,_ in rows}!=names:
        raise SystemExit(f"missing/duplicate audits in {file}")
    for name,axes in rows:
        if not set(filter(None,axes.split(', '))) <= allowed:
            raise SystemExit(f"forbidden axiom in {name}: {axes}")
print("55 named axiom audits PASS (17 inherited, 38 new)")
PY
cd "$root"
python3 "$src/hole_role_replay.py"
python3 -O "$src/hole_role_replay.py"
python3 "$src/positive_hole_budget_replay.py"
python3 -O "$src/positive_hole_budget_replay.py"
