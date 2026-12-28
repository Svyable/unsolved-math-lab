#!/usr/bin/env bash
# Run from the pinned mathlib checkout via lake env bash.
set -euo pipefail
src=$(realpath "$(dirname "$0")/../../formalization/lean")
for i in Thin Miller Signs Gram Sound Tiles Schedule Bridge Angular Phase Dividend Mobius Distortion Sectors Cutoff Rectangle AngularGram Shoot Wave Neumann Action Modes Energy Index Finite Free Physical Sharp Picone Nodal Morse Slice Transverse Layers Cosine Tensor Box Products Separation Mixed Glue Poisson Cylinder Cell Budget Global Polar Plane Metric Atlas Ring Variational WideArc Constant ArcTrials RingWindow Levels Prefix Remainder Height Rescale RadialPin DiskMode DiskCount DiskBand DiskFinite DiskLimit SharpCut DiskPair DiskInertia DiskRank Restriction RadialCell DiskGrid DiskArc DiskUpper DiskGlue DiskTrial DiskWeyl DiskSamples GridCut LogPhase LogMap LogBounds LogWaves LogTransfer LogIntegral LogMode LogWeyl LogCut; do
  m=EccentricPolya$i
  cp "$src/$m.lean" .
  if grep -En '\b(sorry|admit|sorryAx|native_decide)\b|^[[:space:]]*axiom[[:space:]]' "$m.lean"; then exit 1; fi
  lean -j2 -o ".lake/build/lib/lean/$m.olean" "$m.lean" | tee "$m.log"
  leanchecker "$m"
  case "$i" in
    Phase|Dividend|Mobius|Distortion|Sectors|Cutoff|Rectangle|AngularGram|Shoot|Wave|Neumann|Action|Modes|Energy|Index|Finite|Free|Physical|Sharp|Picone|Nodal|Morse|Slice|Transverse|Layers|Cosine|Tensor|Box|Products|Separation|Mixed|Glue|Poisson|Cylinder|Cell|Budget|Global|Polar|Plane|Metric|Atlas|Ring|Variational|WideArc|Constant|ArcTrials|RingWindow|Levels|Prefix|Remainder|Height|Rescale|RadialPin|DiskMode|DiskCount|DiskBand|DiskFinite|DiskLimit|SharpCut|DiskPair|DiskInertia|DiskRank|Restriction|RadialCell|DiskGrid|DiskArc|DiskUpper|DiskGlue|DiskTrial|DiskWeyl|DiskSamples|GridCut|LogPhase|LogMap|LogBounds|LogWaves|LogTransfer|LogIntegral|LogMode|LogWeyl|LogCut)
      grep -q '^#print axioms ' "$m.lean"
      while read -r decl; do
        grep -Fx "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$m.log"
      done < <(sed -n 's/^#print axioms //p' "$m.lean")
      ;;
  esac
done
echo SIX_REPLAY_PASS
# At q = π² the Dirichlet first mode has zero energy. Counting it as
# strictly negative, or counting the first Neumann cosine, must fail.
sed -e 's/π\^2) 0 1 = 0 := by/π^2) 0 1 = 1 := by/' \
    -e 's/π\^2) 0 1).ncard = 1 := by/π^2) 0 1).ncard = 2 := by/' \
    EccentricPolyaSharp.lean > FalseThreshold.lean
if lean -j1 FalseThreshold.lean > FalseThreshold.log 2>&1; then exit 1; fi
for decl in threshold firstNeumann; do
  line=$(grep -n "^theorem $decl " FalseThreshold.lean | cut -d: -f1)
  if [[ $decl == threshold ]]; then line=$((line+1)); fi
  grep -m1 "FalseThreshold.lean:$line:.*error" FalseThreshold.log
done
echo PHYSICAL_REPLAY_PASS
