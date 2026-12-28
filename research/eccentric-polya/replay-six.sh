#!/usr/bin/env bash
# Run from the pinned mathlib checkout via lake env bash.
set -euo pipefail
src=$(realpath "$(dirname "$0")/../../formalization/lean")
for i in Thin Miller Signs Gram Sound Tiles Schedule Bridge Angular Phase Dividend Mobius Distortion Sectors Cutoff Rectangle AngularGram Shoot Wave Neumann Action Modes Energy Index Finite Free; do
  m=EccentricPolya$i
  cp "$src/$m.lean" .
  if grep -En '\b(sorry|admit|sorryAx|native_decide)\b|^[[:space:]]*axiom[[:space:]]' "$m.lean"; then exit 1; fi
  lean -j2 -o ".lake/build/lib/lean/$m.olean" "$m.lean" | tee "$m.log"
  leanchecker "$m"
  case "$i" in
    Phase|Dividend|Mobius|Distortion|Sectors|Cutoff|Rectangle|AngularGram|Shoot|Wave|Neumann|Action|Modes|Energy|Index|Finite|Free)
      grep -q '^#print axioms ' "$m.lean"
      while read -r decl; do
        grep -Fx "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$m.log"
      done < <(sed -n 's/^#print axioms //p' "$m.lean")
      ;;
  esac
done
echo SIX_REPLAY_PASS
