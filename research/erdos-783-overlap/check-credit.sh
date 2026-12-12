#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474"
mkdir -p .lake/build/lib/lean
: > build.log
for mod in ScalarRepair Incidence SharpBridges WeightMoments RepairGeometry CreditRepair CreditAllocation; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$mod.lean"; then exit 1; fi
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
done
python3 - <<'PY'
import re
from pathlib import Path
expected={'Erdos783.Credit.'+s for s in 'pointwise_credit credit_conservation pairCredit_nonneg energy_le_of_local local_of_no_triples energy_nonneg energy_insert repair_energy repair_of_local_credit repair_no_triples uniform_point uniformAllocation allocation_cut energy_le_of_allocation repair_of_allocation'.split()}
allowed={'propext','Classical.choice','Quot.sound'}
seen=[]
t=Path('build.log').read_text()
if 'sorryAx' in t: raise RuntimeError('admitted dependency')
for name,ax in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",t,re.M):
    if set(filter(None,(a.strip() for a in ax.split(','))))-allowed: raise RuntimeError((name,ax))
    if name.startswith('Erdos783.Credit.'): seen.append(name)
if len(seen)!=len(expected) or set(seen)!=expected: raise RuntimeError(seen)
print('PASS',len(seen),'named standard-only audits')
PY
python3 check_credit.py
python3 -O check_credit.py
