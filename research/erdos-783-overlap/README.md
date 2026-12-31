# Erdős #783: finite overlap repair

Research date: 2026-12-12. A finite structural variant, separate from the
known asymptotic value theorem for #783.

## Latest written result and separate Lean status

The sharp written theorem is now

    (N+1) * mu(A\B)^2 <= 4 * sum_{n=1}^N max(r_A(n)-1,0),

under the same local small-denominator budget. Thus the deletion cost is at
most 2*sqrt(N/(N+1))*sqrt(D_N(A)), and the universal squared coefficient 4 is
optimal. The complete elementary proof, exact lower-wall family, and
N+1/N+2 boundary are in [SharpRepair.md](SharpRepair.md).

The existing Integration.lean proves the coefficient-18 theorem and has now
completed its pinned local Lean build with standard-axiom audits. The coefficient-four arithmetic
theorem has not yet been connected end to end in Lean. Partial SharpBridges.lean
interfaces and the separately checked CoreGeometry.lean (Lean 4.36.0) have their own
verification scope; they do not certify the complete coprime-set result.
The older coefficient-18 proof below is retained as a mapped formalization donor.

## Verified Lean theorem: coefficient eighteen

**Locally verified in Lean 4.33.1 with warnings fatal and standard-axiom audits.**
All six arithmetic source modules have completed their builds at the source blobs
recorded below. The separate core geometry gate uses Lean 4.36.0. The full
coefficient-four arithmetic integration remains open; no certificate is transferred
to it from the verified coefficient-eighteen theorem.

Let N be a positive integer and A any finite set of positive pairwise-coprime
integers. Put

- mu(A) = sum_{a in A} 1/a;
- r_A(m) = #{a in A : a divides m};
- D_N(A) = N^{-1} sum_{1 <= m <= N} (r_A(m)-1)_+;
- T = {a in A : a^2 <= N}, H = A \ T.

Assume only mu(T) <= 1. Then there exists B subset A with

    a*b > N for every distinct a,b in B,
    mu(A \ B)^2 <= 18 D_N(A).

Thus the deletion cost is at most sqrt(18 D_N(A)). This strengthens the earlier
5 sqrt(D) argument and weakens its hypothesis mu(A)<=1 to mu(T)<=1.
There is no restriction a<=N, and denominators exceeding N may be retained.
The statement contains no unproved sieve estimate or asymptotic input.

The checked Lean declaration is
Erdos783.exists_separated_repair_sq_le in Integration.lean.
Its total-budget corollary is exists_separated_repair_total_budget.

The lower-bound converse D_N(A)<=mu(A\B) holds for every such B, by counting
deleted divisors. This converse and the near-minimizer corollary below are written
consequences unless named separately in a completed Lean audit.

## Shape first: the exact repair geometry

Two small denominators always have product <=N. Two large denominators always
have product >N. Therefore any separated subset retains at most one small
denominator.

Every separated subset of A is contained in one of these canonical repairs:

    H;
    B_d = {d} union {b in H : d*b>N}, for d in T.

Adding the remaining permitted denominators can only reduce deletion cost.
Consequently the exact optimal deletion cost is the minimum of

    mu(T),
    mu(T)-1/d + sum_{b in H, d*b<=N} 1/b  (d in T).

The formal geometry is independent of a reciprocal budget. Coprimality is used
when translating product separation into literal disjointness of multiples.

This finite optimizer is useful even when the defect estimate is not available.
It turns optimization over all subsets of A into at most |T|+1 explicit choices.

## Coefficient-eighteen proof mapped to the current Lean theorem

Let e2 and e3 be the elementary symmetric sums of degrees two and three in
the reciprocals of T, and write s=mu(T).

For every nonnegative integer r,

    choose(r,2) <= (r-1)_+ + choose(r,3).

Double-count this inequality over m=1,...,N for the actual divisors in T.
Pairwise coprimality turns simultaneous divisibility by distinct denominators
into divisibility by their product.

For a pair a,b in T we have ab<=N and

    floor(N/(ab))/N >= 1/(2ab).

For triples, floor(N/(abc))/N <= 1/(abc). Therefore

    D_N(T) >= e2/2 - e3.

The elementary weighted identity 3e3<=s e2 and s<=1 give

    e2 <= 6 D_N(T) <= 6 D_N(A).

If T is empty, take B=A. Otherwise let d=min T and w=1/d. Write r=s-w and let

    C={b in H : d*b<=N},  t=mu(C).

Because every reciprocal in T is at most w,

    s(s-w) <= s^2 - sum_{a in T} 1/a^2 = 2e2.

Thus s*r<=12D_N(A).

A second count follows a fixed pivot. At each m divisible by d, the number
of members of C dividing m is at most r_A(m)-1. Sum over m, use coprimality,
and apply the same half-floor inequality to every d*b<=N. This yields

    w*t <= 2D_N(A).

The two canonical repairs H and B_d cost s=w+r and r+t. Set z=min(w+r,r+t).
If 2z<=3r, then s>=z and s*r<=12D give

    2z^2 <= 3s*r <= 36D.

Otherwise w,t>z/3, and w*t<=2D gives z^2<18D.
Hence a canonical repair has squared cost at most 18D.

No limit, prime-distribution theorem, probabilistic independence, or imported
structural stability conjecture is used.

## Superseded scalar route retained as a donor

ScalarRepair.lean also proposes

    (w+r)r + 6wt <= 12D
      => 23 min(w+r,r+t)^2 <= 288D.

This follows by completing the square:
24zr+144(z-r)^2 = 23z^2+(12r-11z)^2, with z=min(w+r,r+t).

The sharper coefficient-four proof bypasses this intermediate route. It is not
assumed by the constant-18 main theorem, and no coprime-set certification is
inherited from this standalone scalar interface.
Sharpness fixtures in ScalarRepair concern only the displayed scalar budgets;
they do not assert the optimal constant for arithmetic families.

## Near equality in the union bound

Let U_N(A) be the proportion of integers through N with no divisor in A.
There is the exact identity

    U_N(A)-1+mu(A)
      = D_N(A) + sum_{a in A}(1/a - floor(N/a)/N) >= D_N(A).

Thus the sharp written theorem implies that if mu(A)<=C<=1 and
U_N(A)<=1-C+epsilon, a separated repair costs at most
2*sqrt(N/(N+1))*sqrt(epsilon). This is a written consequence, not a completed
Lean corollary. For fixed C<=log 2, the linear value 1-C is the known asymptotic
extremal value, so this is a quantitative structural statement in that regime.
The proof of the finite implication needs no prime number theorem.

This does not classify the prime-tail near-minimizers above log 2. There the
gap from the elementary union bound need not tend to zero. That remains a
different structural problem.

## Falsifiers and boundaries

1. **Retaining a pivot is necessary.** A={2}, N>=4 has D=0. Deleting all small
   elements costs 1/2, so that shortcut cannot prove a defect-sensitive repair.
2. **Coprimality is essential to the overlap interpretation.** A={6,10}, N=30
   has ab=60>N, but both divide 30. Product separation alone gives geometric
   cost zero while the actual defect is 1/30.
3. **A linear modulus is impossible.** A={m,m+1}, N=m(m+1) has
   D=1/[m(m+1)] and optimal deletion cost 1/(m+1). The ratio cost/D=m diverges.
   This proves the square-root exponent cannot be replaced by any exponent
   greater than one half with a uniform constant. This family does not
   determine the optimal square-root coefficient.
4. Positive-integer, empty-family, unit-denominator, exact-product boundary,
   outside-interval, and neighboring-endpoint controls are explicit.

## An unconditional lower wall for the coefficient: four

The squared coefficient cannot be less than **4**, even under the total
reciprocal budget and with every denominator small. This is a written
elementary obstruction, separate from the Lean certification status above.
The matching coefficient-four upper bound is proved in SharpRepair.md. This
section does not change the coefficient 18 in the existing Lean theorem.

Fix an integer k>=2, and put

    L = lcm(1,...,k-1),
    m = L*t+1, where t>=3k,
    A = {m+i*L : 0<=i<k},
    N = 2*m^2-1.

Each member of A is congruent to 1 modulo L. A common divisor of the i-th
and j-th members divides L*(j-i). Since it is coprime to L, it must divide
j-i; but j-i divides L. The common divisor is therefore 1.

The largest denominator is at most 4m/3, so its square is strictly below
2m^2 and hence at most N. Every pair product belongs to (N/2,N], and every
triple product exceeds N. Thus each pair has exactly one common multiple
through N, and no integer through N has three divisors from A. Consequently,

    D_N(A) = choose(k,2) / N.

All pairs conflict geometrically, so every separated subset has at most
one member. Retaining the smallest denominator m is optimal, with exact cost

    tau = sum_{i=1}^{k-1} 1/(m+i*L).

Also mu(A)<=k/m<1. For fixed k, as t tends to infinity,

    tau^2 / D_N(A) -> 4*(k-1)/k.

Letting k grow proves that any universal squared repair coefficient K must
satisfy K>=4. Together with the sharp written theorem in SharpRepair.md, this obstruction
establishes the optimal universal squared coefficient 4. The existing Lean
integration is the separate, verified coefficient-18 theorem.

A compact finite falsifier already rules out K=3: take k=5, L=12, t=100,
m=1201, and therefore

    A = {1201,1213,1225,1237,1249},  N = 2,884,801,
    D_N(A) = 10 / 2,884,801,
    tau = 1/1213 + 1/1225 + 1/1237 + 1/1249,
    tau^2 > 3*D_N(A).

The independent exact-rational replay is constant_wall.py. It also performs the independent strengthened energy scan
and the strict-budget and N+1/N+2 negative controls described in SharpRepair.md.
For the lower-wall family it verifies all gcd and pair/triple thresholds, checks the optimum by enumerating every
subset of the five-element fixture, and includes a literal divisor scan on
a smaller control. The optional --scan flag additionally scans all 2,884,801
integers for the five-element fixture. Its checks use explicit exceptions,
so they remain active under optimized Python.

    python3 constant_wall.py
    python3 -O constant_wall.py
    python3 constant_wall.py --scan

## Reproducibility

The two proof gates have separate pins and scopes:

- Core geometry: Lean 4.36.0, compiler commit
  611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, importing only Init.
- Arithmetic source: Lean 4.33.1 and Mathlib
  0df444a360eaa60ab8c11dca51a86af692955474.

CoreGeometry.lean completed with warnings fatal and eight named axiom reports:
six depend on no axioms; small_members_equal and separated_subset_canonical
use only propext, Classical.choice, and Quot.sound. The exact checked source is
Git blob b727c9170f18f48f9658d3cc8f65d3e5661ad647, SHA-256
cb2eec4ef121bc83e4dbe720f3c76fcfca84f9aaf961978b12ba313715bc6fc5.

The independent core gate is:

    bash check-core.sh

SharpBridges.lean adds three checked interfaces to the arithmetic build:
floor_compensation_sum_le_pred, compensated_pair_floor_bound, and
threshold_vertex_step. They compiled with all three standard-axiom reports.
Their log SHA-256 is
1e05ca8bdb4d3009790df003512f6736b9321f0af5c8f6188a5e37ab48431019.

The complete arithmetic source closure has 44 named exports. Each source below
has a successful warning-as-error build under the pinned Lean 4.33.1 environment:

| Module | Exact source blob | Named axiom reports |
|---|---|---:|
| ScalarRepair | 6b148387588759805da89475dee78ec084eecb02 | 4 |
| Incidence | 8aab02cd99a65c5e6c55302a843ae3a5a68feed8 | 15 |
| SharpBridges | b4db16395750d911d4d212a8aad9147f742dd9f1 | 3 |
| WeightMoments | e0e6abbf1c9758b3ef38644d390d2b0dc09bc5b8 | 8 |
| RepairGeometry | a8c1ac066a51c80e262ede239649379d1db85088 | 10 |
| Integration | 69251b93ced96a1d9930e351f966c768b0a160e4 | 4 |

All reported axioms belong to propext, Classical.choice, and Quot.sound.
Core geometry has its own eight reports and separate CI job. The dedicated
workflow always checks the current exact push SHA; remote CI status must be
read from that run rather than inferred from these local receipts.

The dedicated workflow checks out the exact push SHA, restores pinned
dependencies, compiles the source closure with warnings fatal, requires a
separate axiom report for every listed export, and runs the independent
exact-rational replay in ordinary and optimized Python.

Run from this directory after resolving the pinned dependencies:

    bash check.sh

The audit accepts only propext, Classical.choice and Quot.sound, including
the valid empty-axiom report. Four mutation controls ensure missing, duplicate,
renamed and nonstandard reports are rejected.

The persistent replay uses actual divisor scans for D, and separately enumerates
all subsets for small cases to check the canonical optimizer. Both ordinary and
optimized Python completed successfully on the committed replay: 23,405 families,
including 1,290 whose total reciprocal mass exceeds one, 1,281 independent subset
optimizations, 297 boundary pairs, and 198 endpoint perturbation pairs. Computation
is falsification evidence, not a substitute for the unbounded theorem.

The product-coprimality step is a local finite-set induction using Lean's core
multiplication closure. This removes the extra Nat.GCD.BigOperators dependency;
it changes neither the theorem statement nor the mathematical assumptions.

The separate constant_wall.py replay also passed ordinary and optimized Python:
36,861 admissible families passed the strengthened energy inequality, including
19,691 with nonzero energy. Its coefficient-three falsifier, strict-budget
counterexample, and N+1/N+2 endpoint controls all behaved as specified. The
optional complete scan of the five-denominator fixture gave raw defect exactly 10.

No merge, Palomar registration, upstream theorem claim, or external submission
is part of this work.

## Sources, duplication and license

- Terence Tao, "Sieving by coprime numbers":
  https://terrytao.wordpress.com/wp-content/uploads/2026/02/erdos783-3.pdf
  (known asymptotic value; donor for context).
- Przemyslaw Chojecki, "Erdos Problem #783: sharp asymptotic value and a stability program":
  https://www.ulam.ai/research/erdos783-rem.pdf
  (compare the different prime-tail stability target).
- Erdős problem statement: https://www.erdosproblems.com/783

A bounded exact-statement search did not locate this finite overlap-deletion
bound. That is not a priority or novelty certificate. These proofs were derived
for this task; no external proof text was copied. Mathlib is imported at its
pinned revision under its own license. The MIT license here applies only to the
new files in this research directory.

## Related #460 correction

The earlier matrix called the proper-weight limiting law and centered CRT
fluctuations new candidates. Both already have December 6 notes in
Svyable/erdos-460 at 845af1dce4134112504e8f0458cb1a33a0131ea5:

- research/ProperLimitingLaw.md
- research/RoughCenteredFluctuations.md
- research/FullVarianceLogShells.md
- research/ShortIntervalsAndProperTail.md

They are duplicate donors, not new results of this repair project. The distinct
#460 arbitrary-slot determinant extension is tracked in erdos-460 PR #192.
