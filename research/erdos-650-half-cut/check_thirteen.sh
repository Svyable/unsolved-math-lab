#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version | grep -F 'version 4.33.1,'
if grep -En '\b(sorry|admit|axiom|native_decide)\b' BoundaryDefect.lean HalfCut.lean Thirteen.lean; then exit 1; fi
python3 check_boundary.py
python3 -O check_boundary.py
for pass in 1 2; do
  d="$tmp/$pass"
  mkdir "$d"
  for m in BoundaryDefect HalfCut Thirteen; do
    LEAN_PATH="$d:${LEAN_PATH:?provide the pinned Mathlib path}" lean -DwarningAsError=true -o "$d/$m.olean" "$m.lean" | tee "$d/$m.log"
    if [ "$pass" = 2 ]; then diff -u "$tmp/1/$m.log" "$d/$m.log"; fi
  done
done
python3 - "$tmp/1" <<'PY'
import sys,re
from pathlib import Path
for file,prefix,names in [
  ('BoundaryDefect','Erdos650BoundaryDefect','boundary_column_defect_exact boundary_row_defect_exact far_half_collapse first_cut_defect_exact second_cut_defect_exact two_cut_thirteen aligned_thirteen boundary_column_defect boundary_row_defect first_cut_defect second_cut_defect cut_capacities aligned_capacities neighbor_partition aligned_thirteen_profile aligned_deficient_thirteen thirteen_no_boundary_profile neighborhood_card_thirteen_of_two_cuts low_midpoint_capacity aligned_three_seven_two_impossible'),
  ('HalfCut','Erdos650HalfCut','profile opposite_corners twelve_profile fScale_three_of_le_twelve fScale_three_ten fScale_three_eleven fScale_three_twelve'),
  ('Thirteen','Erdos650Thirteen','hall_of_total lift_window matching_two_cuts matching_aligned thirteen_of_residual universal_iff fScale_thirteen_iff')]:
    text=(Path(sys.argv[1])/(file+'.log')).read_text()
    matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
    expected={prefix+'.'+n for n in names.split()}
    if len(matches)!=len(expected) or {n for n,_ in matches}!=expected:
        raise RuntimeError((file,matches))
    for n,axs in matches:
        if {x.strip() for x in axs.split(',')}-{'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError((n,axs))
print('PASS 34 exact axiom audits, two clean builds')
PY
