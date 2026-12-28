#!/usr/bin/env bash
# Run in the pinned mathlib checkout under lake env.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
dest=.lake/build/lib/lean
check_module() {
  local mod=$1
  if grep -En '\b(sorry|admit|sorryAx|native_decide)\b|^[[:space:]]*axiom[[:space:]]' "$mod.lean"; then exit 1; fi
  /usr/bin/time -f '%e seconds, %M KiB peak' lean -j1 -o "$dest/$mod.olean" "$mod.lean" | tee "$mod.log"
  leanchecker "$mod"
  echo "$mod replayed"
}
if [[ $# -gt 0 ]]; then
  python3 "$src/shard.py" "$1" > "modules-$1"
  while read -r mod; do check_module "$mod"; done < "modules-$1"
  exit 0
fi
for name in Gram Sound Tiles Apply; do check_module "EccentricPolya$name"; done
{ seq 42 53; seq 0 20; } | xargs -P 3 -n 1 bash "$src/verify_strips.sh"
check_module EccentricPolyaClosed
for decl in checkSound stripBound allTiles through300; do
  grep -hF "'EccentricPolya.Trial.$decl' " EccentricPolya{Sound,Tiles,Closed}.log |
    grep -E ' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$'
done
# Mutate the input, keeping all other dependencies intact.
sed '0,/^def v0 /s/^def v0 .*/def v0 : List Z := []/' EccentricPolyaShard0.lean > MissingVector.lean
sed 's/m := 22000/m := 21999/' EccentricPolyaClosed.lean > BadSeam.lean
for mod in MissingVector BadSeam; do
  if lean -j1 "$mod.lean" > "$mod.log" 2>&1; then exit 1; fi
  grep -m1 'error' "$mod.log"
done
echo STRIP_REPLAY_PASS

