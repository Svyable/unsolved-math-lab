# Projection and incidence bridges

This branch develops finite projection, reflection, and incidence mechanisms for the Erdős variants program.
The landing point is a named theorem with its exact assumptions. None of these
files asserts a resolution of Erdős #650, #1143, or #644. A bridge transfers its
proof plan only until the target hypotheses have themselves been established.

The base is PR #130, commit
`2b6d02a1108ce898a26bfc9c0df38b37adc6b898`, whose separate Hall argument proves
`Erdos650HalfCut.fScale_three_of_le_twelve`. The new modules are independent of
that theorem; its certification is not being transferred to them.

## 1. A rectangle, crossed corners, and the exact capacity ten

Draw a left column L and a right column R. A selected track joins u to z and
has midpoint v, so u + z = 2v. All left coordinates lie below all right
coordinates. Different tracks have different gaps z - u.

Write c for the number of selected tracks, l and r for the two carrier sizes,
and b for the number of permitted midpoint values. The exported theorem
`opposite_corners_moment` proves, for every natural number q,

```text
2 q c ≤ min(l,r) (l r - c) + q(q+1)b.
```

There is no maximality or regularity assumption on the selected cells.

### Why it holds

If two different tracks share a midpoint, crossing their endpoints gives two
different outer-grid cells with the same gap. The map on ordered pairs is
injective, because the original track gaps are distinct. Thus the midpoint
collision count is at most the gap collision count of the entire rectangle.

For an integer fiber size n,

```text
(2q+1)n ≤ n² + q(q+1).
```

Summing gives a lower bound of 2qc - q(q+1)b on ordered midpoint collisions.
The full rectangle has lr cells, at least c different gaps, and each gap fiber
has size at most min(l,r). These facts give the upper collision budget.

The all-q family is stronger than fixing q = 2. A separate integer refinement
settles the balanced four-by-four case:

```text
l = r = 4, b ≤ 4  ⇒  c ≤ 10.
```

If c were at least eleven, the sixteen outer cells would have at most five
excess cells beyond one per gap fiber. A gap fiber has size at most four.
At most one fiber can have size four, since two such fibers already consume
six excess cells. The pointwise estimate

```text
n(n-1) ≤ 3(n-1) + 3 · 1[n=4]     (1 ≤ n ≤ 4)
```

therefore bounds ordered gap collisions by 18. Eleven selected tracks on at
most four midpoints require at least 20 ordered midpoint collisions. This is
a contradiction.

The declarations are `excess_five_clashes`,
`opposite_corners_moment`, and `four_by_four_capacity`.

### Falsifier of a stronger projection-only claim

The ten cells

```text
(1,23) (1,31) (3,21) (3,23) (3,29)
(3,31) (5,21) (5,29) (11,21) (11,23)
```

use four left values, four right values, four midpoint values, and ten
distinct positive gaps. The theorem `four_by_four_capacity_sharp` checks all
these facts. It disproves a proposed bound of nine from these hypotheses.

This is an abstract projection witness. It is not an actual divisibility
neighborhood or a counterexample to a Hall matching theorem.

### Exact remaining wall

Replaying the scalar relaxation from PR #130 at thirteen tracks leaves 51
profiles with its q = 2 budget. All integer moments reduce this to 39; the
sharp four-by-four bound reduces it to 36. These are computational profile
counts, not a formal proof of the actual-window transfer.

One surviving profile is

```text
(s,t,l,m,r,i,j,c,b) = (13,13,4,4,4,2,2,10,4).
```

The next bridge must use the arithmetic of consecutive multiples, including
successor/predecessor closure and shared cut positions. The rectangle's
cardinalities alone cannot finish that bridge.

### A reflection obstruction beyond projection counts

The next mechanism uses actual continuation of progressions. Put four middle
marks a < b < c < d between two finite outer blocks L and R, and write
rho_z(x) = 2z-x. Let l_min, l_max, r_min, r_max denote their endpoints.
Assume |L| >= |R| >= 4 and the two strict span inequalities

```text
l_max - l_min < r_min - b,
r_max - r_min < c - l_max.
```

The three closure conditions

```text
rho_a(L) subset R union {b,c,d},
rho_b(L) subset R union {c,d},
rho_d(R) subset L union {a,b,c}
```

are then inconsistent. The written statement works for finite real sets.
[The complete proof](SATURATION-PROOF.md) first removes exceptional middle
marks, then composes reflections into two positive translates. Both translates
would have to fill the same four-point tail; a second composition leaves a
three-point tail. The resulting containments force a positive translate of a
finite set to lie inside itself.

The compact natural-coordinate specialization with exactly four outer marks
on each side is `Erdos650ReflectionSaturation.saturation_obstruction`.
Its three endpoint/width lemmas are in `ReflectionCuts650.lean`.
These four declarations use core Lean, independently of Mathlib. Their
certification belongs to the separate core gate.

In the balanced thirteen-stride profile above, equality in the pair capacities
forces both crossing rectangles to be full. Consecutive multiples then give
the three reflection closures; the shared stride bound supplies the strict
spans. The remaining formal work is to construct the sorted carriers and
transport these facts to the core theorem. The other scalar profiles remain
separate obligations.

The cardinality guard is sharp: L={0,1,2}, middle marks (3,4,5,6),
R={7,8,9} satisfy every geometric hypothesis except the lower bound four.
Replacing both strict spans by non-strict ones is also false: use
L={0,1,2,3}, middle marks (4,5,6,7), R={8,9,10,11}.

A stronger projection-only null uses N=24, L={14,16,20,22},
M={33,36,37,40}, R={50,52,58,60}. It supports ten distinct bounded
half-gaps and eight distinct bounded crossing gaps at each cut, but the
required next mark 46 and preceding mark 30 are missing. This is why actual
closure must be proved on the target side.

## 2. A partially deleted grid and a third projection

Let X and Y be finite subsets of the integers and let S be a subset of X × Y.
Assume the map (x,y) ↦ y-x is injective on S. If each Y-column retains at least
m cells, `fiber_projection_bound` proves

```text
m |Y|² ≤ |2Y-X|².
```

Here 2Y means {2y : y in Y}, not Y+Y.

Let h = |X||Y| - |S|. If each column loses at most δ cells,
`column_defect_projection_bound` gives the robust version

```text
max(0, |X|-δ) |Y|²
  ≤ ( |{2y-x : (x,y) in S}| + h )².
```

Natural-number subtraction implements the positive part in Lean. There is
no nonempty-set assumption: the empty boundaries are included. The total
hole count bounds every column defect, giving
`total_defect_projection_bound` by setting δ = h.

### Why it holds

Choose a nonempty subset U of 2Y minimizing |U-X|/|U|. The retained cells
over U inject into U-X-X via (x,y) ↦ 2(y-x), giving at least m|U| elements.
The Plünnecke–Petridis inequality bounds |U-X-X||U| by |U-X|². Minimal growth
compares U with the full set 2Y; cancellation yields the stated square bound.

Removing h cells removes at most h third-projection values. That separate
count is `projection_deletion_bound`. Keeping the column loss δ separate
from the total loss h prevents the lower bound from collapsing unnecessarily
when holes are spread across many columns.

This is a robust finite corollary of a classical theorem, not a new
Plünnecke mechanism. The primary donor is
[Petridis, New Proofs of Plünnecke-type Estimates for Product Sets in Groups](https://arxiv.org/abs/1101.3507).
The proof calls Mathlib's `pluennecke_petridis_inequality_add`.

### Falsifier and wall

Without difference injectivity the claim fails: the full ten-by-ten integer
grid has m|Y|² = 1000 while |2Y-X|² = 28² = 784.

For an Erdős #1143 application, the missing step is a theorem extracting a
difference-injective grid with useful uniform column density from the actual
prime/divisor tracks. This file supplies neither that extraction nor a new
unrestricted exponent for #1143.

## 3. Seven edges, two covering vertices, and a fourth moment

Consider a finite incidence system with m labeled edges. The star of a
vertex is the set of incident edge labels; d(v) is its size. Suppose m ≥ 7
and every seven distinct edge labels can be covered by two vertices.

The theorem `p7_fourth_moment` proves

```text
choose(m,4) ≤ 35 Σ_v choose(d(v),4).
```

The generic statement `shadow_moment` applies whenever r ≤ p ≤ m and every
p-edge subset has at least r edges in some vertex star:

```text
choose(m,r) ≤ choose(p,r) Σ_v choose(d(v),r).
```

No edge uniformity is needed for either statement.

### Why it holds

A two-vertex cover of seven edges puts at least four of those edges in one
star. Count all four-edge subsets that share a vertex, then count their
seven-edge supersets. Every seven-edge subset is counted at least once.
The exact binomial identity cancels the number of supersets of a fixed
four-edge subset and gives the coefficient choose(7,4) = 35.

If every degree is at most Δ and total incidence is at most mk,
`p7_incidence_bound` proves the integral consequence

```text
(m-1)(m-2)(m-3) ≤ 35 k (Δ-1)(Δ-2)(Δ-3).
```

The real-valued consequence m ≤ 3 + (35k)^(1/3)(Δ-1) is an algebraic
interpretation of this theorem; it is not a separate audited declaration
in this module. For nonempty edges, choosing one vertex per edge also gives
the usual transversal bound τ ≤ m. That selection step is not asserted here.

Compared with a fifth-moment route of order Δ k^(2/5), the fourth moment
gives order Δ k^(1/3). Consequently the degree regime Δ = o(k^(2/3))
would suffice for a sublinear edge bound. This is a degree-sensitive route;
it is not a claimed improvement of the unrestricted Erdős #644 constant.

### Sharpness and necessary assumptions

Take seven distinct rank-two edges. Four contain a center a, three contain
another center b, and each edge also contains its own private leaf. The degrees
are 4, 3, and seven ones. Thus Σ choose(d(v),4) = 1 and choose(7,4) = 35:
the coefficient cannot be lowered under the stated hypotheses.

The four audited sharpness declarations check support, rank two, the
two-center cover, and equality with strict failure at coefficient 34.

Six disjoint singleton edges satisfy the exact-seven condition vacuously,
but choose(6,4) = 15 and the fourth-moment sum is zero.
`seven_guard_needed` records why the m ≥ 7 guard is essential.
Seven disjoint singletons falsify removing the local cover condition.

## Verification and provenance

Toolchain: Lean 4.33.1. Mathlib:
`0df444a360eaa60ab8c11dca51a86af692955474`.

Run:

```sh
node research/erdos-projection-defects/check.mjs
python3 research/erdos-projection-defects/verify.py --scope core
python3 research/erdos-projection-defects/verify.py --mathlib /path/to/pinned/mathlib
```

The verifier copies the exact sources into a fresh directory, compiles each
with warnings treated as errors, and checks all 23 named transitive axiom
reports. The allowlist is only `propext`, `Classical.choice`, and
`Quot.sound`; no proof holes, custom axioms, native decision evaluation,
or unsafe definitions are accepted in these sources.

The controls cover 147 structured projections, 200 seeded partial grids,
three empty boundaries, all 65,536 subsets of one sharp four-by-four grid,
the scalar-profile regression, sharp and boundary hypergraphs, and 200 seeded
incidence families. They also deliberately delete hypotheses and require
the resulting false claims to fail. Computational controls do not replace
kernel checking.

Collision transport is adapted with attribution from PR #130. The projection
growth donor is the existing Mathlib formalization of Petridis. The shadow
argument is elementary double counting. These exact formulations have not
been cleared for a global novelty claim; do not label this branch a literature
record or submit it as a resolution.

CI checks out the PR's exact head and prints that SHA. Independent jobs check
the four core declarations and the nineteen Mathlib declarations. Consult the PR's
verification record for the actual exit status; the existence of this workflow
is not evidence that a run passed.

