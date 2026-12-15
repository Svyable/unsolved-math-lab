#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean --version | grep -F 'version 4.33.1'
base=../erdos-677-units/Seven.lean
echo "3977d2ccf1464571213ab42b9e8345a48e0721dc5079f5998a9f0afb9f3fd45e  $base" | sha256sum -c -
modules=(Seven FiveAux FiveHeight FiveShape FiveRay FiveGap FiveSpacing FiveRounding FiveDecode FiveTest FiveFilter FiveSmall FiveLink FiveUpper FiveSplit FivePower FiveReverse FiveStrip FiveWidth FiveGrid FiveDual FiveRowPoly FiveRowBounds FiveDescent FiveRow FiveTriple FiveBoth FiveMirrorPoly FiveMirrorBounds FiveMirror FiveEight FiveResidual FiveMirrorTest FiveCofactor FiveAll FiveMass FiveLift)
if grep -En '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b' "$base" Five*.lean; then
  exit 1
fi
for run in a b; do
  mkdir "$work/$run"
  cp "$base" Five*.lean "$work/$run/"
  (
    cd "$work/$run"
    export LEAN_PATH="$PWD"
    for m in "${modules[@]}"; do
      lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean"
    done
  ) | tee "$work/$run.log"
done
diff -u "$work/a.log" "$work/b.log"
python3 - "$work/a.log" <<'PY'
import re
import sys

expected = {'Seven.' + n for n in (
    'five universal carry correction period mod60 exact_equation rising residue_table '
    'minimum_period controls').split()}
expected.update('Seven.Gap.' + n for n in (
    'identity nonvanishing pole height shape control ray determinant extract spacing '
    'lacunary five_of_products product_gap bracket round root_eq recover reconstruction '
    'unique_denominator hit_iff ratio_five_iff scale_divides test_controls necessary '
    'smallBlocks link cap noLargeLink collisionData exceeds noSingleLink dividesPair '
    'powerChain split primePowerExcluded remaining splitControls '
    'tangent factorZ pairParity splitPair dividesReverse concentrate somewhere '
    'reverseHeight stripError farCenter farther largeCenter wide grid cellCap noTwoCells chainCell '
    'twoChains twoPowers gridRemaining reverseLink reverseCap reverseWide dual dualRemaining gridControls').split())
expected.update("Seven.Gap.Row." + n for n in "contact rowHeight descent noSmallCover noRowCover noThreeCells threeChains threePowers tripleRemaining probe rowEscape splitControl twoWayControl".split())
expected.update("Seven.Gap.Mirror." + n for n in (
    "contact rowHeight cone noSmallCover padded numeratorSplit bothSplit threePowers "
    "completes disjoint bothPass remaining edge rejectsGrid acceptsNoncollision fiveDivides transfer fiveColumns sharedFive squareCase odd").split())
expected.update("Seven.Gap.All." + n for n in (
    "cellBound chainBound apart forcedSplit fourteen budget mass six multiplier").split())
expected.add("Seven.Gap.Lift.sixBranches")
expected.add("Seven.Gap.Lift.fixedModulus")
count = len(expected)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for line in open(sys.argv[1], encoding='utf-8'):
    m = re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line.strip())
    if not m or m[1] not in expected:
        raise ValueError(line)
    expected.remove(m[1])
    if m[2] and set(m[2].split(', ')) - allowed:
        raise ValueError(line)
if expected:
    raise ValueError(expected)
print(f'{count} distinct named axiom checks passed twice')
PY
python3 checks.py | tee "$work/normal"
python3 -O checks.py > "$work/optimized"
diff -u "$work/normal" "$work/optimized"
