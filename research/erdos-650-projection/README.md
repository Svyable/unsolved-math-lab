# Open 3N matching is a three-projection problem

**Status:** written proof of both transfers and the exponent statement; exact integer
replay; Lean arithmetic core only. Historical priority not claimed. This concerns the
open 3N variant, not the original Erdős #650 with length 2N.

Let f₃(m) be the minimum maximum matching size over m distinct positive strides at
most N and windows (x,x+3N), x real and x≥1. For a finite set G of integer pairs
(a,b), write A, B, C for its projections a, b, a+b. Let g(m) be the minimum of
max(|A|,|B|,|C|) over |G|=m with b−a injective, and put g(0)=0. Then

    g(max(0,⌊m/2⌋−1)) ≤ f₃(m) ≤ 3g(m).

## From a projection set to a real arithmetic obstruction

Translate the coordinates so that both lie in [0,D], with D≥1. Set H=(2D)!,
h=HD, K=12h+1, N=13h+1, o=6h. For each (a,b) use stride d=K+H(b−a)
and first offset w=o+2Ha. The strides lie in [1,N], are distinct, and are
pairwise coprime: a common prime of two strides cannot divide H (each stride is
1 mod H), but then it divides the nonzero difference of their unscaled differences,
whose absolute value is at most 2D. Every such prime divides H, a contradiction.

CRT supplies an integer x≥1 with x≡−w mod d simultaneously. For every stride the
only offsets in (0,3N) are w, w+d, w+2d: w−d<0 and w+3d≥3N, while the three
named offsets are strictly inside. They belong to three layers of sizes |A|, |C|,
|B|, so the entire matching has size at most |A|+|B|+|C|.

## Reverse transfer

In an arbitrary instance write r for the maximum matching size. By König's
theorem choose a vertex cover of size r. At least m−r strides are not in the
cover. All their hits are in the covered neighborhood, of size at most r.
Each of these strides d<N has at least three consecutive hits since 3N>3d.
Discard d=N if present (it might have only two in an aligned open window).
From each remaining stride take the first and third of a consecutive triple.
Their differences are distinct (2d), the two coordinate projections have size
at most r, and the sum projection has size at most r because it is twice a hit.
If r<m/2 this yields at least max(0,⌊m/2⌋−1) pairs. If r≥m/2 the desired
inequality is immediate since g(k)≤k. This proves the lower transfer.

## Tensor power and growth exponent

Each of the six ordered off-diagonal pairs from {0,1,3} has a different signed
difference, and the three projections each have size three. Take coordinatewise
base-seven digit products. Their signed differences use digits −3 through 3, so
equality of two difference words forces equality of the final digits modulo
seven, then equality of all digits by induction. Thus f₃(6^k)≤3^(k+1), and by
monotonicity f₃(m)=O(m^(log₆3)). Already k=2 gives 36 strides and 27 marks;
any 28 of its strides are also a Hall obstruction.

For an arbitrary seed with M≥2 pairs and maximal projection size g(M), take a
base beyond the spread of its difference digits. Its k-fold power gives M^k
pairs and at most g(M)^k values in each projection. Monotonicity and rounding up
the tensor depth show that limsup log g(m)/log m ≤ log g(M)/log M for every
M≥2. The liminf is at least the infimum of those same ratios by definition.
The two transfers then give f₃(m)=m^(θ+o(1)) with
θ=inf_{M≥2} log g(M)/log M. For example θ lies in [1/2, log₆3], since
G⊆A×B. Determining θ is a separate question.

## Reproduction and context

Run `python3 research/erdos-650-projection/replay.py` (also with `-O`).
It reconstructs actual CRT endpoints and independently enumerates all the hits by
division in the open window. `ProjectionCore.lean` formalizes the exact
three-hit iff, digit injection and scaled difference identity, with a named axiom
audit. It does not yet formalize the CRT, matching or asymptotic wrappers.

Related: [van Doorn–Li–Tang](https://arxiv.org/abs/2603.28636) solve the original
2N problem and note the threshold at 3N; [Chen](https://arxiv.org/abs/2607.26450)
uses sum–difference theory for a distinct full-moduli interval-length problem.

## General real stretches: checked realization direction

`StretchRealization.lean` proves `Erdos650Stretch.realize_open_stretch`:
given finitely many integer progressions (translate the starts to be
nonnegative), with distinct steps at most D, and any real k ≤ c < k+1, there
is an actual open cN window whose hits are exactly the prescribed layers,
up to a common affine transformation in each layer. In particular, the sum
of the layer sizes bounds the union of available multiples. The theorem
includes strict endpoints, a positive origin, and valid strides at most N.
It does not rely on a theorem about prime progressions. Green–Ruzsa,
[§4, Proposition 4.1](https://link.springer.com/article/10.1007/s10998-018-0270-z#Sec4),
is the prime-union antecedent. The six-pair example above is the classical
three-projection seed, not a priority claim.

The construction first chooses a rational phase P/Q between c−k and 1.
With H=D!, use strides H(Qt+d)+1 and starting offsets H(Pt+a).
Distinct strides are pairwise coprime and all four endpoint inequalities
hold for a common sufficiently large t. CRT chooses a single origin.
Each hit has the form x+HPt+j(HQt+1)+H(a+jd): the dependence on the
original row is exactly through its j-th projection.

The module also checks a reserved-congruence CRT lemma and bidirectional
preservation of every old row under an allowed translation. These support
a future graph-preserving splice, but do not certify the splice, Hall
comparison, or exponent limit. The real-stretch reverse Hall direction
must discard at most the maximal stride at an integer stretch; otherwise
every stride has k consecutive hits. The original length-2N problem
is not a claim of this branch.

Run `python3 research/erdos-650-projection/stretch_replay.py` (also with
`-O`). The controls reconstruct 30 actual CRT windows for integer and
noninteger stretches and check both aligned endpoints explicitly.
