# Finite mechanisms: implementation record

Candidate integration for PR #122. The previous five-declaration arithmetic
spine passed CI at 1491b81b26d04ace0c5f9e534afaf6fbc762508b. New modules must
pass the exact-head workflow before being described as certified.

## Cube-width variant (#322)

For t >= 2, N = 2t^3 - 3t and H = 4t give two different sorted triples
(N+t,N+t,N+4t) and (N,N+3t-1,N+3t+1) with equal cube sums.
They obey H^3 = 32N + 24H. Repeated entries within a triple are allowed.

The new finite lower target is unconditional: for every nontrivial collision
in [N,N+H], with N >= 0, either N^2 <= 3NH^2 + H^3 or
32N + 16H <= H^3. The implementation derives first-moment freezing,
second-moment parity and nonvanishing, and the shifted Chebyshev bound from
the actual interval and collision hypotheses. It does not assume those
conclusions as axioms.

The two square certificates are Q_H(x)+H^3 = 2x(4x-3H)^2 and
H^3-Q_H(x) = 2(H-x)(4x-H)^2, where
Q_H(x)=32x^3-48Hx^2+18H^2x-H^3.

Written consequence: liminf H_3(N)/N^(1/3) = 32^(1/3).
The formal files currently target the finite inequalities and explicit
unbounded family; the minimum-width definition and real liminf transport are
not implemented. Priority is unverified. The global multiplicity-growth
problem #322 is not resolved.

Falsifier: N=1,H=5, triples (2,3,6) and (1,5,5) have equal cube sums251
and equal first moment11, but H^3 < 32N+24H. The family's +24H correction
cannot be promoted to a universal bound. This counterexample is itself a
Lean theorem.

The six-distinct family is kept separately, with uniform H^3 <= 767N.
Its stronger distinctness convention is not silently inherited by the
sharp repeated-entry family.

## Actual-multiples mechanism (#650)

TwoCutSaturation defines each crossing using Euclidean integer division.
It proves crossing injectivity, then derives failure of simultaneous
Cartesian saturation from maximal-stride divisibility. Under the additional
spacing hypothesis a <= d-c for every stride, the maximal row and column
give 2s+m <= (l+r)m+1, where s is the number of strides and l,m,r are the
three finite carrier sizes. The missing-cell budget is proved by finite
union/intersection counting rather than assumed.

Remaining wall: transport the actual open-window endpoint conventions and
the possible boundary stride to the full f_3(10) specification, with all
residual profiles checked. This record does not claim that full theorem.

## Finite construction and extraction obstruction (#840)

QuasiSidon proves cross-sum uniqueness from explicit Sidon addresses,
pairwise coprime steps k <= p_i <= 2k and scale Q=4k^2+1.
The actual set has tk points and at least choose(t,2)k^2 distinct sums.

QuasiSidonCore proves the complementary deletion bound: a Sidon subset of
t length-k progressions has at most tr points whenever
k-1 < choose(r+1,2). It uses unique positive differences and finite covering.
The concrete example has48 points, at least864 sums, and Sidon cores of
size at most20.

Remaining wall: an explicit unbounded supply of all finite certificates,
the compact ambient bound and asymptotic transport, plus priority review.
The extremal constant in Erdős840 is not improved by this finite result.

## Certification contract

Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
All named audit reports must occur exactly once and use only
propext, Classical.choice and Quot.sound. Warnings are errors.
No sorry, new axiom or native_decide is permitted in the compiled modules.
The original finite regression checker runs both normally and with -O.
The workflow checks the pull-request head, not an unrelated merge commit.

No licence is newly asserted; no external proof code was copied.
Do not merge or submit to Palomar from this implementation record.
