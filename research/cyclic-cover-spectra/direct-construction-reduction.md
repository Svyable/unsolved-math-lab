# CV-15 — Preferred direct construction (draft 0.2 proof architecture)

2026-12-06. AI-assisted P2 proof draft, P1 finite controls. No independent referee or full formal verification.

Canonical complete proof: https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7465605448

Companion nonattainment theorem: https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7465612983

Evidence: https://github.com/Svyable/unsolved-math/commit/dac2df784d8874a5801ddbe9ecf68b21ad9e0af9 (4 tests passed, Git blob 865d3a0bb03688d75a500f6c6cf7582c644be949).

## Reduction

Replace draft 0.1's power inflation and quotient-preserving correction in its main proof by direct interpolation inside the intersection of the derived subgroup of F_k and the periodic-identification kernels N_t for t in S. Small excluded degrees have exact-period generating tuples in alternating groups; all large degrees are represented by long-marker windows in A5. Every N_t has nontrivial image in every simple target, so finite normal-intersection interpolation applies. The marker and small-degree kernels are distinct even when the target is A5 (small-degree tuples have no identity entries). All desired degrees are trivial automatically. No Bass–Serre lemma or reference-knot quotient is needed. Retain both earlier lemmas as optional companion results, not prerequisites.

## Stronger conclusions

Fixed A5 suffices for large-degree near-maximal rank witnesses for every finite admissible S and epsilon. Choose r>=max(3,max S), T>=r-1, marker length r+4 and A=r+4+Tr. Blocks of every length A..2A-1 give all n>=A; free-symbol fraction at least 1-(r+4)/A-2/r. Correcting small degrees is now simultaneous interpolation, not a separate word operation. No enormous W computed. The normalized fixed-target representation-count limsup is strictly below 1 for each individual word, by exclusion of constant nonidentity blocks of length k+1. Its supremum is 1 at each exact finite S, not attained. This is NOT an upper bound on the actual group rank and does not settle rank attainment or infinite spectra.

## Prior art and Palomar scope

Hall (1936), DOI 10.1093/qmath/os-7/1/134, and Lubotzky, arXiv:1211.6575, section 2 and Remark 1, already establish direct-power and generating-tuple word interpolation. Silver–Williams (1996), DOI 10.1007/BF02761041, and their 1999 Trans AMS work establish representation shifts, entropy and periodic counts. Kanenobu–Sumi DOI 10.18910/77230 and Kanenobu–Marumoto DOI 10.18910/7001 are the geometric input. Edjvet–Swan DOI 10.1080/10586458.2014.888379 and Cremona–Edjvet are closely related cyclic-presentation research. Novelty of the exact-spectrum-constrained near-maximal fixed-A5 synthesis remains to be established. First formalize the abstract cyclic-presentation theorem independently of geometric realization; next extend the checked normal-intersection algebra to heterogeneous simple targets, derive kernel separators, then formalize marker and periodic constraint lemmas. No Palomar or external submission yet.
