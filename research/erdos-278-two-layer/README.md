# Two-layer K₃,b counting theorem for Erdős #278

## Theorem and actual objects

For every natural number b and every binary edge coloring of K₃,b, let m₂ count unordered monochromatic two-edge matchings and m₃ count unordered monochromatic three-edge matchings. Then

    (b - 2) m₂ = b (b - 1) (b - 2) + 2 m₃.

The source defines the actual counts from three color functions on the first b natural numbers. Values outside those columns are unused. The three row pairs separately enumerate two-edge matchings; the distinguished three rows enumerate three-edge matchings once each. There is no finite search hypothesis or assumed counting identity.

The proof first establishes the binary triple identity (one monochromatic pair, plus two extra pairs for a monochromatic triple). It sums that identity over actual matchings and proves that every fixed two-edge matching has exactly b−2 possible extensions.

## Certification

TwoLayer.lean is byte-for-byte the source whose local replay on Lean 4.36.0 returned exit 0 before the workspace disconnected on 12 December 2026. The named theorem matching_identity used exactly propext, Classical.choice and Quot.sound. It contains no proof placeholders or extra axioms. It imports Lean only.

The dedicated workflow is configured to replay the committed source, audit the named declarations transitively, reject placeholders and nonstandard axioms, and run independent positive/negative Python controls in normal and optimized modes. Remote status must be checked at the resulting commit; this note does not claim a green run.

Run with Lean 4.36.0 available on PATH:

    python3 research/erdos-278-two-layer/verify.py
    python3 research/erdos-278-two-layer/check.py
    python3 -O research/erdos-278-two-layer/check.py

Set LEAN to an absolute compiler path when needed.

## Exact matching-polynomial extension

When b≥3 the identity gives

    m₂ = b(b−1) + 2m₃/(b−2).

For a proper uniform cylinder system with q=1/(dL dR), dL≥b and dR≥3, the sum of the two conditional layer measures is

    3bq − m₂q² + m₃q³
    = 3bq − b(b−1)q² − m₃q²(2/(b−2)−q).

The coefficient is positive. One row of one color and two rows of the other color attain m₃=0. This yields the written matching-polynomial optimum 3bq−b(b−1)q².

Cost.lean adds a proposed kernel proof of the exact scaled optimum using the actual counts. For b≥3 and b−2≤2D it states, for every binary coloring,

    b(b−1)D + m₃ ≤ D m₂,

with equality in the corresponding minimum D m₂−m₃ attained by the row split. It also states the exact maximum of the signed integer numerator 3bD²−D m₂+m₃. The more general inequality allows k m₃ whenever k(b−2)≤2D.

The sign condition is b−2≤2D. The superficially similar D(b−2)≥2 is false: b=5,D=1 and a monochromatic coloring give m₂=m₃=60 and cost zero, below the alleged minimum20. A separate kernel negative control records this.

**Status boundary:** TwoLayer.lean has the recorded successful local replay. Cost.lean was prepared after the workspace disconnected and is a candidate until its exact-commit CI succeeds. The verifier now builds both modules freshly and audits nine named declarations. No success is inherited from the counting checkpoint.

Neither source certifies endpoint-label refinement, inclusion-exclusion for arbitrary cylinders, CRT transport to residue classes, density existence, or the full Erdős #278 conjecture. The independent Python controls for b=3 and b=4 check the polynomial consequence but are not substitutes for those transports.

## Falsifiers and boundaries

- The identity remains valid at b=2, but has coefficient b−2=0. Coloring each column differently gives m₂=m₃=0, so extending the lower bound m₂≥b(b−1) to b=2 is false.
- Three colors invalidate the binary triple identity. Coloring the three rows differently at b=3 gives no monochromatic pairs or triples.
- A sum of conditional layer measures is twice the actual covered density when an independent fair parity selects the layer. The factor 1/2 cannot be dropped.
- For unequal prime coordinates the intersection weights differ. A uniform matching-polynomial optimum does not transfer unchanged to actual distinct primes.

## Attribution and exact wall

The source was independently written. The endpoint-refinement and matching-polynomial reductions are prior-art mechanisms; see StanfordLeanClub/erdos-problems, paper v12, Theorem 4.1, pinned at 08fc6786e3c0ac6667756df24ce6158bf03e3d67:

https://github.com/StanfordLeanClub/erdos-problems/blob/08fc6786e3c0ac6667756df24ce6158bf03e3d67/problems/278/paper/current/erdos278_paper.md

Schroeder's local-saturation and signed independence-polynomial framework is also relevant prior art. No external source code was copied. The user's written two-layer optimization supplied the mathematical target. Priority for that optimization is provisional; this core counting formalization does not certify novelty.

Next formal target: attach the exact counting identity to proper cylinder intersections, then certify refinement and the weighted CRT density deficit. The clone carries only the verified counting identity; no density theorem has crossed yet.
