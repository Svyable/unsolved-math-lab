# Sharp finite overlap repair: coefficient four

Research date: 2026-12-12.

## Status and theorem

**Written proof complete, independently reviewed in this session.** The exact
coprime-set theorem below is not yet an end-to-end Lean theorem. The existing
Integration.lean proves the earlier coefficient-18 bound and has completed its
pinned Lean 4.33.1 build with standard-axiom audits. The three SharpBridges.lean
floor/scalar interfaces have also passed. Neither those interfaces nor the
independently checked CoreGeometry.lean (Lean 4.36.0) certify the full
coefficient-four arithmetic theorem.

Let N be a positive integer and A a finite set of positive pairwise-coprime
integers. Define

    r_A(n) = #{a in A : a divides n},
    S_N(A) = sum_{n=1}^N max(r_A(n)-1,0),
    D_N(A) = S_N(A)/N,
    mu(A) = sum_{a in A} 1/a,
    T = {a in A : a^2<=N},    H = A\T.

Assume only mu(T)<=1. There exists B subset A such that distinct a,b in B
always satisfy ab>N, and

    (N+1) * mu(A\B)^2 <= 4 * S_N(A).

Equivalently,

    mu(A\B)^2 <= [4N/(N+1)] * D_N(A).

The coefficient 4 is optimal as a universal coefficient: every smaller
coefficient fails on an explicit family described below. This does not claim
an optimal coefficient for each fixed N. No upper bound a<=N is required.

## 1. Shape before counting

Two members of T always have product at most N; two members of H always have
product greater than N. Thus a separated subset can contain at most one member
of T. The canonical repairs are

    H,
    B_a = {a} union {b in H : ab>N}, for a in T.

Every separated subset is contained in one of these repairs. Adding permitted
members reduces the reciprocal deletion cost. Hence the exact optimum is

    tau = min( s, min_{a in T}(s-w_a+t_a) ),
    s = mu(T),    w_a = 1/a,
    t_a = sum_{b in H, ab<=N} 1/b.

When T is empty, the only candidate is H=A and tau=0.

This geometric statement does not use coprimality or the reciprocal budget.

Introduce the weighted conflict energy

    E_N(A) = sum_{ {a,b} subset A, a!=b, ab<=N } 1/(ab).

Each unordered pair is counted once. There are no H-H terms. Put

    Q = sum_{a in T} w_a^2,
    X = sum_{a in T} w_a*t_a.

Then 2E=s^2-Q+2X. We claim that

    tau^2 <= 2E.                                      (G)

If T is empty, both tau and E vanish. Otherwise set delta=s-tau and
w_max=max_{a in T} w_a. Every displayed canonical cost is at least s-w_max,
while tau<=s. Therefore

    0<=delta<=w_max,    delta^2<=w_max^2<=Q.

For each a in T, the inequality tau<=s-w_a+t_a gives
t_a>=w_a-delta. Multiplying by w_a>=0 and summing yields X>=Q-delta*s.
Consequently,

    2E = s^2-Q+2X
       >= s^2+Q-2*delta*s
       >= (s-delta)^2 = tau^2.

This is a weighted split-graph inequality. Its use here is justified by the
explicit product-threshold geometry above; no graph theorem is assumed.

## 2. Actual multiplicity and Bonferroni

For j=2,3 write

    I_j = sum_{n=1}^N choose(r_A(n),j).

Counting the same incidences by their denominator subsets, coprimality gives

    I_2 = sum_{ {a,b} subset A } floor(N/(ab)),
    I_3 = sum_{ {a,b,c} subset A } floor(N/(abc)).

A subset whose product exceeds N contributes zero. For every nonnegative
integer r,

    max(r-1,0) >= choose(r,2)-choose(r,3).

For r=0 this is immediate; for r>=1 the difference on the right minus the
left equals (r-1)(r-2)(3-r)/6, which is nonpositive. Hence

    S_N(A) >= I_2-I_3.                                (B)

These are counts on the actual interval, with no independence approximation.

## 3. The floor-compensation lemma

Fix an admissible unordered pair P={a,b}, so ab<=N, and put

    q_P = floor(N/(ab)),
    C_P = sum_{c in T\P} floor(q_P/c).

The pair contains a member of T: two members of H would have product greater
than N. Removing this positive reciprocal contribution from the budget gives

    mu(T\P)<1.

Thus C_P<=q_P*mu(T\P)<q_P. Since C_P is an integer and q_P>=1,

    C_P<=q_P-1.

This strictness is essential. A generic version with only mu(C)<=1 is false:
q=1 and C={1} have sum floor(q/c)=1>q-1. That control cannot occur for the
actual remainder T\P because P removes a positive-weight small endpoint.

The elementary integer remainder bound gives

    N+1 <= ab*(q_P+1).

Combining the last two inequalities,

    (N+1)/(ab) <= q_P+1 <= 2*q_P-C_P.                 (F)

This is the decisive compensation: the available integer rounding gain pays
for the triple intersections that would otherwise weaken Bonferroni.

## 4. Charge every triple at least twice

Integer division composes:

    floor(floor(N/(ab))/c) = floor(N/(abc)).

Therefore C_P counts the intersections obtained by adjoining a small
denominator to P. On summing over admissible pairs, a triple U is counted
exactly |U intersect T| times, each with weight floor(N/prod(U)).

Every nonzero triple intersection contains at least two small denominators.
Indeed, if two of its denominators belonged to H their product would already
exceed N, and multiplication by the third positive denominator could not
decrease it. Thus

    sum_P C_P >= 2*I_3.

Sum (F) over all admissible pairs and apply (B):

    (N+1)E
      <= 2I_2-sum_P C_P
      <= 2(I_2-I_3)
      <= 2S_N(A).                                    (E)

Combining (G) with (E) proves

    (N+1)tau^2 <= 4S_N(A).

Selecting a canonical repair attaining tau completes the theorem. The empty
pair set causes no exception: all terms vanish and A itself is separated.

## 5. The coefficient-four obstruction

Fix k>=2. Let L be any positive common multiple of 1,...,k-1, choose t>=3k,
and set

    m=L*t+1,
    a_i=m+i*L  (0<=i<k),
    A={a_0,...,a_{k-1}},
    N=2m^2-1.

The compact replay uses L=lcm(1,...,k-1). Since a_i is congruent to 1 modulo L,
a common divisor of a_i and a_j is coprime to L but divides L*(j-i). It
therefore divides j-i, which divides L; the common divisor is 1.

The largest denominator is at most 4m/3, so its square is strictly below
2m^2 and hence at most N. Every pair product lies in (N/2,N], and every triple
product exceeds N. Therefore

    S_N(A)=choose(k,2),    D_N(A)=choose(k,2)/N,
    mu(A)<=k/m<1,
    tau=sum_{i=1}^{k-1} 1/(m+i*L).

For fixed k and t tending to infinity,

    tau^2/D_N(A) -> 4*(k-1)/k.

Letting k grow rules out every universal coefficient below 4. This construction
uses only elementary divisibility, and does not require a prime-distribution
theorem.

A small coefficient-three falsifier is

    k=5, L=12, t=100, m=1201,
    A={1201,1213,1225,1237,1249}, N=2,884,801,
    D=10/2,884,801,
    tau=7,460,751,244/2,295,773,442,025.

Here tau^2/D equals

    80288063713084664989700168 / 26352878485536580180503125,

which is greater than 3. The replay checks the rational inequality directly
and checks the exact optimum over all 32 subsets.

## 6. The N+1 energy factor has its own exact boundary

Take A={m,m+1}, m>=2, and N=2m(m+1)-1. The only overlap is at m(m+1), so

    E=1/[m(m+1)],    S_N(A)=1,    (N+1)E=2.

Replacing N+1 by N+2 in (E) makes the inequality false at the same input.
This proves that the additive N+1 correction is individually sharp for the
energy bridge. It does not determine the best repair coefficient at each
fixed N.

## Verification and formalization boundary

constant_wall.py contains four distinct checks:

- The explicit coefficient-three repair falsifier, with exact rational costs
  and exhaustive subset optimization.
- Independent divisor scans for the strengthened (N+1)E<=2S inequality.
- The N+1 equality/N+2 failure controls at m=2,7,97.
- The q=1,C={1} counterexample to weakening the generic strict-budget condition.

The current scan contains 36,861 admissible families: 35,830 exhaustive
families through N=25, 1,024 deterministic random families, and seven targeted
families. Of these, 19,691 have nonzero energy. The exhaustive enumeration
includes the unit denominator; random cases vary the denominator range
separately from N. Targeted cases include the near-unit budget
{2,3,7,43}, with actual triple and fourfold intersections.

The five-element falsifier was additionally checked by enumerating all
2,884,801 integers, giving raw defect exactly 10. The final replay source passed both ordinary and optimized Python, and also
passed its optional full divisor scan. These finite checks are falsification
evidence, not a substitute for the proof above.

The remaining Lean obligation is to connect the actual finite energy,
the strict pair remainder budget, triple charging, and weighted canonical
repair identity. Partial scalar/floor interfaces and checked unweighted
geometry must not be presented as that completed integration. The older
coefficient-18 proof is verified in its existing Lean source and remains a donor.

No external proof text was copied. The mechanism was derived and independently
audited in this session. A bounded literature search is not a novelty or
priority certificate.
