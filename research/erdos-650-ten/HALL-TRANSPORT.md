# Ten-point Hall transport

**THEOREM, locally kernel checked.** The complete Hall transport and all-real open-window theorem compile in a fresh proof directory on Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with warnings as errors. All ten named declarations use standard axioms only. No certification is inherited from the donor branches. Consult PR #124's exact-head workflow for the separate CI result.

## Exact statement

The declaration `Erdos650.Ten.fScale_three_ten` has type
`Erdos650.fScale 3 10 = 10`. The stronger declaration
`fScale_three_eq_self_of_le_ten` states this for every natural `m ≤ 10`.

The unchanged definition `fScale` comes from lab PR #99,
commit `4911121d8841980d9af4215ecae12a4990db9c3b`,
`research/erdos-650-123-1005/Erdos650Nine.lean`,
blob `a1901f053fc1687fc925f1be24a214cda80b8213`.
For each `A ⊆ {1,...,N}` of cardinal `m` and every real `x ≥ 1`,
it requires `m` distinct representatives and distinct positive multiples
in the **open** interval `(x,x+3N)`. No conjectural geometric or arithmetic
transport premise appears in the theorem statement.

## Mechanism

The integer-window Hall proof retains both individual cut capacities.
A deficient set with at most ten strides has the unique profile
`(s,l,m,r)=(10,2,5,2)`, by the unchanged `TenCore.unique_deficiency`.
Since the first-cut injection then has ten inputs and ten possible pairs,
every actual left/middle pair is attained by a stride.

That surjectivity supplies the arithmetic data, including divisibility,
rather than postulating closure of an abstract nine-point picture.
The least left point and largest middle point imply that the latter
is strictly below the second cut. Consequently every next multiple is
strictly below the open right endpoint, even when the stride equals N.
The two successors of the largest middle point exhaust the right block.
Backwards through the five middle points, successor closure forces doubling
around the larger left point. The same actual stride also supplies the
intermediate triple multiple. It lies between consecutive middle points,
contradicting the certified finite `saturated_impossible` theorem.

Hall yields a matching in `(k,k+3N)` for every natural k.
For real x, choosing `k=floor x` places that integer window inside
`(x,x+3N)`, because its elements are integers. This includes integral and
nonintegral x without treating a boundary point as interior.

## Evidence and reproduction

The new exact-head workflow pins Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
It compiles the unmodified Nine donor, TenCore, and TenHall in a fresh
directory with warnings as errors; checks both donor blob identities;
rejects proof escapes; and audits ten named declarations for only
`propext`, `Classical.choice`, and `Quot.sound`.

Run `python3 research/erdos-650-ten/replay.py --mathlib /path/to/pinned/mathlib`,
followed by the existing `check.py` in normal and optimized Python.
The finite controls include strict endpoints, the stride N,
the missing-intermediate-multiple falsifier and its perturbation.

No claim of historical novelty or of a new solution of the original
2N problem is made. Van Doorn, Li and Tang,
[arXiv:2603.28636v1](https://arxiv.org/html/2603.28636v1),
already solve that problem and distinguish the regime c≥3.
Initial exact-ten searches found no match; they do not establish priority.
No Palomar, upstream submission, merge, or extension to eleven through
thirteen is included. AI-assisted.
