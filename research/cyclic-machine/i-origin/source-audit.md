# Source audit matterasmachine/matterasmachine (gh API, Dec 11 2026)

Repo single repo, updated 2026-12-11. Papers/code much more honest than slides/X framing. README claim "True nature discovered, everything execution" unsupported by papers' own limits.

## Papers
1. Geometric occupancy weighted histories: q^L ensemble exact geometric; birth-death geometric iff gain lambda_n=(n+1)lambda imposed; thermal/Planck identification not derived. Correct conditional math, known ballot/Catalan.
2. Thermodynamic equilibrium: stars-bars geometric, temperature definition gives Bose-shaped mean, reversible kernel detailed balance. Explicit coarse-graining postulate equal occupancy weights essential; not QM/full Bose/Planck; ontology needs distinctive prediction. Correct standard stat mech/zero-range.
3. Directional escape: constant hazard exact q^L benchmark; spatial sim approx geometric TV .005-.112, held-out kernel .0027-.0152; anisotropy substantial axis .714 vs diag .591 size20-49, no universal speed/rotational invariance. Honest.
4. Least-action taxicab: S=-log P definition, independent-block multinomial large deviation quadratic kinetic, potential lemma assumes exp(beta V dt) support. Explicit not quantum phases/Feynman, relativistic, gauge, gravity origin, persistent dynamics. Field lemma near-tautological admitted.
5. Momentum drift gravity bridge: nonlinear drift E v~n/N^2 sim matches; gravity only if lambda(r)~M/r^2 assumed, G identification conditional. Inverse square not derived.
6. Taxicab Euclidean rotation: update rule expected drift E Delta(X,Y)=(-Y,X)/N, z=x+iy dz/dtau=iz, e^{i tau}. This is genuine i mechanism candidate: complex structure J quarter-turn from perpendicular update. Limits: expectation only, stochastic fluctuations/boundary/N drift not controlled in note; rotation of internal imbalance, not wavefunction amplitude/propagator/Born/interference between histories. Rule itself chosen to rotate (right->up etc), orientation postulate encoded in update table. No code in repo for this paper found in tree.

## Code
C++ sims seeded, results files. Code implements stated stochastic models; no QM amplitude code, no Bell, no Lorentz test. Entropy code verifies quadratic expansion numerically.

## Verdict source
Conditional combinatorics/stat mech mostly correct and self-limiting. Novelty interpretive ontology, not formulas. Slides e^{iS} QM claim exceeds papers: least-action paper explicitly excludes quantum phases. Taxicab rotation is bridge seed: i as J operator from perpendicular exchange, needs amplitude superposition + Born + propagator derivation.
