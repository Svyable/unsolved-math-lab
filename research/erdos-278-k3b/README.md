# Erdős #278: two-color K3b matching identity and exact polynomial optimum

**Scope:** a finite structural step toward the two-layer full-capacity variant.
This is not a full resolution of Erdős #278.
**Verification:** candidate pending kernel replay; the build and theorem-level axiom output, not this sentence, determine certification.

## Exact statement and encoding

Let b be a natural number. Color each edge of the complete bipartite graph
K3b with one of two colors. Let m2 and m3 count its monochromatic unordered
matchings of sizes two and three, across both colors.

MatchingIdentity.lean defines these counts directly. Columns are natural
numbers below b; the coloring has type Fin 3 -> Nat -> Bool, and values outside
the first b columns are ignored. A pair is represented once by its increasing
row pair (0,1), (0,2), or (1,2) and its ordered distinct columns. A triple is
represented once by its three columns in row order. This avoids any division
by permutation counts.

The main identity is

    (b - 2) m2 = b(b - 1)(b - 2) + 2 m3.

Natural subtraction is truncated. The identity holds for every b, including
0, 1, and 2. The optimization requires b >= 3.

The proof counts extensions of a monochromatic pair to a three-edge matching.
Each pair has b - 2 extensions. Each three-edge matching has one monochromatic
pair if both colors occur, and three if it is monochromatic. The finite-sum
lemmas certify both descriptions for all b; the identity is not assumed.

## Exact optimization already captured by the core

For a positive integer scale d, define

    score = 3 b d^2 - m2 d + m3.

For b >= 3 and b - 2 <= 2d, the theorem matching_polynomial_optimum states

    max_color score = 3 b d^2 - b(b - 1)d.

One entire row in the first color and the other two rows in the second color
attains the maximum. The proof establishes the pair/triple penalty inequality

    b(b - 1)d + m3 <= m2 d

before forming the signed score, so no natural-number subtraction can
silently truncate the objective.

For d = dL*dR with dL >= b and dR >= 3, full_capacity_polynomial_optimum
checks the sign hypothesis. Dividing by d^3 gives the written matching
polynomial value

    3b/d - b(b - 1)/d^2.

The normalization is the sum of the two conditional layer measures; a
uniform two-state core contributes an additional factor of one half.

## Bridge ledger: what crosses and what remains

| Step | Status in this module |
| --- | --- |
| Explicit monochromatic pair and triple definitions | Implemented |
| Arbitrary-b extension double-count | Main Lean target |
| Exact scaled polynomial optimum and attaining coloring | Main Lean target |
| Sign condition from full capacities | Main Lean target |
| Endpoint label refinement for arbitrary cylinder labels | Written donor; not formalized here |
| Finite product inclusion-exclusion identifies coverage with polynomial | Written donor; not formalized here |
| CRT and natural-density transport for actual residue classes | Not formalized here |
| Weighted unequal-prime deficit | Not formalized here |
| General Erdős #278 | Unresolved by this work |

The source imports Init only and does not assume the matching identity,
refinement, inclusion-exclusion, or CRT as axioms. Its score is an explicitly
defined polynomial, not a definition of actual covered density.

## Controls

The file includes positive row-split and all-one-color K3,3 controls.
For b=2, different colors on the two column stars give m2=m3=0. With d=6,
the actual polynomial score is 216 while the invalid b>=3 formula gives 204.
This is a formal negative control for the lower bound on b.

check.py independently enumerates unordered edge subsets, rather than using
the Lean nested-sum implementation. It checks all 512 colorings of K3,3 and
all 4096 of K3,4, the exact maxima, the b=2 boundary, a three-color falsifier,
and a falsifier when the polynomial sign condition is dropped. It uses
explicit exceptions so that checks remain effective under python3 -O.

## Reproduce

With Lean 4.36.0 on PATH:

    lean -j1 -DwarningAsError=true research/erdos-278-k3b/MatchingIdentity.lean
    python3 research/erdos-278-k3b/check.py
    python3 -O research/erdos-278-k3b/check.py

The Lean file prints the axioms of the named main theorems and the b=2
falsifier. No sorry, admit, native_decide, or new axiom is used in the source.
Kernel exit 0 and the printed axiom sets must be checked before promotion.

## Sources and attribution

The finite double-count and implementation here were written independently.
The local refinement and matching-polynomial framework are prior work:

- [StanfordLeanClub v12, Theorem 4.1, pinned source](https://github.com/StanfordLeanClub/erdos-problems/blob/08fc6786e3c0ac6667756df24ce6158bf03e3d67/problems/278/paper/current/erdos278_paper.md).
  Its final section identifies the analogous bipartite layer-union problem as
  a further direction. The full-capacity one-layer formula is a donor, not
  claimed as a new mechanism here.
- [Michael Schroeder, Erdős #278 publication v1](https://michaelschroeder.ai/research/Erdos278/erdos-278-publication-v1.pdf):
  local saturation and signed independence-polynomial framework, as cited
  in the preceding written research note.
- [Stijn Cambie, arXiv:2508.18270v2](https://arxiv.org/abs/2508.18270):
  structured congruence families and complexity context.

No external implementation has been copied. Mathematical priority of this
specific specialization remains provisional; this work does not certify
global novelty, a Palomar duplicate check, or the parent problem's resolution.
