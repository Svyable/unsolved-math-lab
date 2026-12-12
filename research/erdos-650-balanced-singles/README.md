# Actual single-row falsifier and a three-corner obstruction

**Two results:** a finite arithmetic falsifier to the proposed bound of nine
single-middle rows. It survives equal four-point thirds, a balanced five/five
split of the single-row midpoints, and complete progression closure. This
is not a counterexample to the thirteen-stride matching statement. A separate
finite additive theorem excludes the configuration of three multiple-middle
rows that the principal thirteen-stride profile would also need. Its
actual-neighborhood transport is written below and remains outside the
formal Hall conclusion.

The certified twelve-stride argument in
[PR 130](https://github.com/Svyable/unsolved-math-lab/pull/130), source
`2b6d02a1108ce898a26bfc9c0df38b37adc6b898`, leaves the scalar profile
`(s,t,l,m,r,i,j,c,b)=(13,13,4,4,4,2,2,10,4)`. The following actual window
shows that even strengthening the single-row part of that profile by
progression closure cannot force `c <= 9`. A successful exclusion must
also use the three remaining multiple-middle rows, or another hypothesis
that this ten-stride family does not satisfy.

## Exact window

Take `N = 258` and the integer start

    k = 213791802952164976868.

The window is strictly open: `(k,k+774)`. The ten strides are

    A = {199,203,205,209,213,215,219,223,225,229}.

Subtracting `k` from each available multiple, their entire neighbor union is

| Third | All relative positions |
|---|---|
| `(0,258]` | 157, 169, 177, 189 |
| `(258,516]` | 382, 386, 388, 392 |
| `(516,774)` | 587, 595, 607, 615 |

Every stride has exactly three available multiples, one in each third.
These are actual integer divisibilities at the same start, not independently
assigned residues or an arbitrary geometric relaxation.

| Stride | Left | Middle | Right |
|---:|---:|---:|---:|
| 225 | 157 | 382 | 607 |
| 229 | 157 | 386 | 615 |
| 213 | 169 | 382 | 595 |
| 219 | 169 | 388 | 607 |
| 223 | 169 | 392 | 615 |
| 205 | 177 | 382 | 587 |
| 209 | 177 | 386 | 595 |
| 215 | 177 | 392 | 607 |
| 199 | 189 | 388 | 587 |
| 203 | 189 | 392 | 595 |

The midpoint of the middle third is relative position 387. Five rows use
382 or 386, and five use 388 or 392. The midpoint fiber sizes in increasing
order are `(3,2,2,3)`. Both outer sets have four points, and all ten strides
are distinct.

The simultaneous congruences `k = -u (mod a)`, where `u` is the first entry
in the row for `a`, have least nonnegative solution `k` above and period

    886444980314005156275 = lcm(A).

Each row is complete: its previous progression point is at or before `k`,
and its following point is at or after `k+774`. The same relative pattern
recurs after adding any nonnegative multiple of the period to the start.

## What the example rules out

It falsifies a universal nine-row bound based only on the following data:
four actual marks in each outside third, four actual middle marks, ten
distinct strides, one middle hit per row, five rows on each side of the
middle midpoint, and inclusion of every available multiple of those strides.

It does not supply thirteen strides on twelve marks. The independent exact
check tests every possible additional stride `1 <= a <= 258`: only the ten
listed strides have all their available multiples among these twelve marks.
At this endpoint there is no missing eleventh, twelfth, or thirteenth stride
to add without enlarging the neighbor union.

A positive control gives a matching of all ten strides to distinct marks:

    225:382, 229:157, 213:169, 219:388, 223:615,
    205:587, 209:386, 215:392, 199:189, 203:595.

The absolute representative is `k` plus the displayed mark.

## The missing three rows: an additive obstruction

Let the two lower middle marks be `v0,v1` and the upper marks be `w0,w1`.
If the principal profile were an actual Hall failure, its counts would force
all eight cells of `L × {v0,v1}` and all eight cells of `{w0,w1} × R` to be
occupied by actual consecutive crossing pairs. Their differences are distinct
within each rectangle, since a difference recovers the stride.

This saturation forbids an internal gap `v1-v0` in `L` and an internal gap
`w1-w0` in `R`: either gap would make two crossing cells have the same
stride. `crossing_injective_avoids_gap` states this implication.

There are exactly three rows with multiple middle hits. None can have three
middle hits. Indeed, the first three would be `v,v+a,v+2a` with `2a<N`.
Among four ordered middle coordinates, either the first two fill the lower
half or the last two fill the upper half. Thus `a` equals one of the two
forbidden half gaps. The inequality `2a<N` also forces two consecutive
available multiples in each outside block, contradicting the corresponding
forbidden gap. The finite order implication and outer bounds are separate
theorems in `MultiCorner.lean`.

Each remaining multiple-middle row therefore occupies one cell `(v,w)` of
the two-by-two middle grid and has outer coordinates

    u = 2v-w,       z = 2w-v.

Three distinct rows occupy three different cells. Relabel the full row as
`v0` and the full column as `w0`. The occupied cells are then
`(v0,w0),(v0,w1),(v1,w0)`. No order assumptions are needed after relabeling.

Reflect the two left coordinates from the full row across `v1`. Unless one
equals the exceptional left coordinate `2v1-w0`, both reflected points must
be in `R`; their difference is the forbidden gap `w1-w0`. Hence one of the
two coordinates must coincide with the exception. Because `v0 != v1`,
the only possible equality gives

    2(v1-v0) = -(w1-w0).

Apply the same argument to the full column and reflect across `w1`.
It gives

    2(w1-w0) = -(v1-v0).

The two equalities force both gaps to vanish, contradicting distinct middle
marks. This is the order-free theorem `three_corners`. It uses reflection,
two explicit completion hypotheses, and the two forbidden-gap hypotheses;
it has no solver or cardinality-search premise.

**Formal boundary:** the generic crossing-gap, reflection, three-corner,
three-middle-point, and outer-bound statements are the new Lean targets.
Extracting these hypotheses from the private finite sets in
`HalfCut.lean`, and composing them into a revised Hall theorem, remains a
transport step. Other thirteen-stride profiles also remain. A solver answer
is not used to cross either boundary. The earlier solver experiment is not
a dependency of the short additive argument.

## Verification boundary

The source `BalancedSingles.lean` and its dedicated exact-source workflow
state the precise kernel-checked assertions. The Python checker independently
enumerates divisibility, reconstructs the CRT solution, tests the period,
checks every possible extra stride, and verifies a full matching. It runs
both normally and under optimization with explicit exceptions, not removable
Python assertions.

No full `f_3(13)=13` theorem, historical priority, or transfer of certification
from PR 130 is asserted. The small saturated-rectangle elimination studied
alongside this example remains a separate solver result until its own kernel
proof and actual-neighborhood transport are complete.

## Reproduce

Run the dedicated script from the repository root:

    bash research/erdos-650-balanced-singles/replay.sh

The Lean version is pinned to 4.33.1. The module uses Lean core only. It
does not import a solver, a custom axiom, or the earlier matching conclusion.
