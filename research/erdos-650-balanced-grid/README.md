# A stricter balanced-grid collision cost for Erdős #650

**Status: proof candidate with a complete Lean proof script; compiler confirmation is pending.** The local executor repeatedly disconnected during validation. The dedicated workflow compiles this exact head twice with warnings as errors, rejects proof bypasses, and audits the transitive axioms. This work does not claim the matching theorem at thirteen.

The starting point is [Lab #130](https://github.com/Svyable/unsolved-math-lab/pull/130), pinned at `2b6d02a1108ce898a26bfc9c0df38b37adc6b898`. Its theorem already reaches every cardinality at most twelve. This refinement targets the remaining Hall profiles at thirteen, avoiding a duplicate ten-point proof.

## New structural input

Let \(L,R\subset\mathbb N\) be nonempty finite sets with the same cardinality \(h\), with every element of \(L\) less than every element of \(R\). For a difference \(d\), write
\[
e_d=\#\{(u,z)\in L\times R:z-u=d\}.
\]
Each \(e_d\le h\). A full fiber, with \(e_d=h\), projects bijectively onto both coordinate sets. It therefore sends \(\min L\) to \(\min R\), so
\[
d=\min R-\min L.
\]
Consequently **at most one difference fiber is full**. This uses the order and the equal outer cardinalities, information that the old uniform multiplicity cap discarded.

For a nonempty nonfull fiber, \(e_d(e_d-1)\le(h-1)(e_d-1)\). A full fiber needs one additional charge of \(h-1\), and there is at most one. If the grid has at least \(c\) distinct differences, its number of ordered collisions is bounded by
\[
(h-1)(h^2-c+1).
\]

Now take the same \(c\) single-middle-hit rows used by #130. Their outer differences are distinct and their midpoints occupy at most \(b\) marks. The established opposite-corner injection and the midpoint lower bound give the new candidate theorem
\[
\boxed{4c\le (h-1)(h^2-c+1)+6b.}
\]
Use this together with the old bound \(4c\le h(h^2-c)+6b\); neither dominates the other for all parameters.

## Exact progress and remaining gap

At \(h=4\), the new bound is \(4c\le3(17-c)+6b\).

- With no lost endpoint, \(b\le4\), so \(c\ge11\) is impossible.
- With one lost endpoint, \(b\le3\), so \(c\ge10\) is impossible.

These two exclusions remove exactly six of the 51 relaxed thirteen-point profiles in #130: the three half-splits \((i,j)=(1,3),(2,2),(3,1)\), for either \((t,c,b)=(13,11,4)\) or \((12,10,3)\). The exact integer replay leaves 45 profiles relative to that pinned baseline. The later boundary-defect candidate on #130 at `e3af6c2f6f2e3ab698d55046cf7a4608e1f24160` gives additional aligned-endpoint constraints and can overlap the three lost-endpoint exclusions here; the new no-loss exclusions and the general balanced-grid lemma are separate.

The principal obstruction
\[
(s,t,l,m,r,i,j,c,b)=(13,13,4,4,4,2,2,10,4)
\]
still satisfies both collision bounds. No actual arithmetic counterexample follows from a surviving scalar profile. A proof at thirteen still needs a further constraint, likely one that couples the multiple-hit rows to the same grid.

## Declarations and verification

`Balanced.lean` contains:

- `full_difference_fiber_unique`: the new ordered-grid structural lemma.
- `opposite_corners_balanced`: the new cost, for arbitrary finite row data satisfying the same midpoint and distinct-gap conditions.
- `balanced_thirteen_no_loss` and `balanced_thirteen_with_loss`: the scalar exclusions.

Counting and corner transport are adapted from the pinned #130 source in the same repository. No new third-party proof implementation is incorporated.

The exact controls enumerate the thirteen-point scalar frontier, test all equal-sized pairs of subsets of two separated nine-point sets through size four, and retain falsifiers for deleting equal cardinality or uniqueness of the full fiber. They also replay #130's existing arithmetic controls. These checks are independent evidence and are not premises of the Lean declarations.

Reproduction uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
python3 -O research/erdos-650-balanced-grid/check.py
lean -DwarningAsError=true research/erdos-650-balanced-grid/Balanced.lean
```

Set `LEAN_PATH` to the pinned Mathlib build and package libraries, as in [the workflow](../../.github/workflows/erdos-650-balanced-grid.yml). The existing through-twelve source remains the base result.
