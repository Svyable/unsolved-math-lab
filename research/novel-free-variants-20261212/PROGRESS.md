# Unconditional finite mechanisms — 12 December 2026

## Evidence and scope

This work stays in draft PR #122. The target is a new unconditional mechanism
for a variant, not ownership of a parent Erdős conjecture.

The previous five-declaration arithmetic spine passed exact-head CI at
1491b81b26d04ace0c5f9e534afaf6fbc762508b. Earlier local builds also checked
the old six-distinct cube family, the sharper repeated-entry family, and the
abstract first-moment freezing lemma, each with standard axioms only.
Those successes do not certify the expanded sources in this commit.

**Current expanded proof status: written proofs and Lean implementation
candidates; exact-head kernel audit required.** The local executor repeatedly
disconnected and later timed out on single Lean processes without diagnostics.
The initial integrated CI run48985407848 remained queued. A read at14:43UTC
showed377 queued workflow runs in this repository. No queued run is counted
as success. The final PR head and its run are the authoritative evidence.

The workflow pins Lean4.33.1 and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, compiles every module with warnings
as errors, requires one report for each of the62 named declarations, and
allows only propext, Classical.choice and Quot.sound. No sorry, new axiom
or native_decide is allowed. Targeted imports and cache reuse limit resources.
The workflow cancels only superseded runs of this same PR.

## 1. Triple cubes: sharp local leading constant

### Exact specification

For positive integer N, let H_3(N) be the least nonnegative integer H for
which two different unordered multisets of three positive integers in
[N,N+H] have equal cube sums. The same definition can require all six bases
to be distinct. The complete written argument below proves in both cases

    liminf H_3(N) / N^(1/3) = 32^(1/3).

The finite statements and explicit witnesses are implemented in Lean.
The minimum-width definition and real liminf transport are not formalized.

### Geometry first

After scaling the interval to[0,1], the extremal shape is

    {1/4,1/4,1} versus {0,3/4,3/4}.

That shape and its Chebyshev interpretation are prior art. The proposed local
arithmetic contribution is to perturb the coincident points into integer
bases with second-moment difference exactly2, then choose a translation
that cancels the remaining cube defect.

For offsets x in[0,H], use

    Q_H(x)=32x^3-48Hx^2+18H^2x-H^3.

The entire interval bound follows from two square identities:

    Q_H(x)+H^3 = 2x(4x-3H)^2,
    H^3-Q_H(x) = 2(H-x)(4x-H)^2.

Thus -H^3 <= Q_H(x) <= H^3. No external Chebyshev theorem is assumed by
the Lean implementation.

### Backwards proof of the lower bound

Write Delta_j for the difference of the two offset power sums.
Translated cube equality expands to

    3N^2 Delta_1 + 3N Delta_2 + Delta_3 = 0.

Interval membership implies |Delta_2|<=3H^2 and |Delta_3|<=3H^3.
If N^2>3NH^2+H^3, the integral first moment must vanish.
Then Delta_2 is even because x^2=x modulo2.
If Delta_2 were zero, all three moments would agree; the cubic whose roots
are the three bases would coincide, making the sorted triples identical.
Hence |Delta_2|>=2.

Subtracting the two Q sums gives

    Delta_Q = -(96N+48H)Delta_2.

Its absolute value is at most6H^3, so

    H^3 >= 32N+16H.

The complete finite statement has no moment or scale assumption:

    collision and N>=0
      => N^2<=3NH^2+H^3 OR 32N+16H<=H^3.

A further explicit corollary implemented here is

    collision and N>=27680 => H^3>=32N.

To see the numeric threshold, a counterexample with H^3<32N would satisfy
N<3H^2+32, hence H^3<96H^2+1024. H>=97 is impossible, while H<=96
would give N<27680.

Principal declarations:
cubic_collision_width_dichotomy and cubic_collision_eventual_lower.
The implementation derives the moment conditions from actual interval
membership, sortedness, nonidentity and cube equality.

### Matching six-distinct family

For every integer u>=0 set

    N=16u^6+144u^5+508u^4+888u^3+794u^2+330u+46,
    H=8u^2+24u+14.

The two triples are

    A=(N+2u^2+6u+2, N+2u^2+6u+4, N+H),
    B=(N, N+6u^2+16u+7, N+6u^2+20u+13).

Their six bases are strictly ordered as B1<A1<A2<B2<B3<A3.
The successive gaps are

    2u^2+6u+2, 2, 4u^2+10u+3, 4u+6, 2u^2+4u+1.

Direct expansion gives equal cube sums and

    H^3-32N=256u^4+1536u^3+3488u^2+3552u+1272.

The base has degree6 and the defect degree4, so H^3/N tends to32.
The implementation also proves N>u, positivity, and H^3<=60N.
The first witness is

    48^3+50^3+60^3 = 46^3+53^3+59^3 = 451592,

with N=46,H=14. Independent symbolic expansion and exact evaluations at
u=0,1,2,10 passed before Lean compilation.

ChebyshevDistinct.lean contains the full family and its interval conditions.
The older family with uniform constant767 remains as a separately verified
earlier construction, not the headline bound.

The simpler repeated-entry family has N=2t^3-3t,H=4t for t>=2:

    (N+t)^3+(N+t)^3+(N+4t)^3
      = N^3+(N+3t-1)^3+(N+3t+1)^3,

and H^3=32N+24H. Its first witness is(12,12,18) versus(10,15,17).

### Falsifier

For N=1,H=5, triples(2,3,6) and(1,5,5) have equal cube sums251.
They refute the stronger universal correction H^3>=32N+24H:
125<152. The family identity cannot be promoted to a universal bound.
This counterexample is an explicit Lean declaration.

### Duplicate boundary

The exact local threshold is a novelty candidate, not priority-certified.

* Giraudin, A Chebyshev bound for the constant in the Prouhet–Tarry–Escott
  problem, Hexagon2611.00618v1, explicitly gives the same normalized cubic
  extremizer. Its ideal-PTE hypothesis equates the first two moments;
  our translated collisions use a nonzero second-moment gap.
  https://hexagonmath.org/pdf/2611.00618v1
* Jameson, Equal sums, sums of squares and sums of cubes, gives the same
  shape and moment rigidity. These are donors, not new claims.
  https://eprints.lancs.ac.uk/id/eprint/152960/1/equalsums.pdf
* Chen's survey, AppendixA.1.6, credits equal-first-and-third-moment
  parametrizations to Moessner1939. A new parametrization alone is not
  enough for priority.
  https://arxiv.org/abs/2506.11429
* Garaev–Garayev–Konyagin establish sharp two-term cube collision thresholds
  at square-root scale. They do not state the triple cube-root result in
  the sections checked.
  https://arxiv.org/html/2602.08807v2

The main #322 multiplicity-growth assertion remains untouched.

## 2. Compact quasi-Sidon sets with no linear Sidon core

### Fully explicit finite target

For every prime p>=3, put M=p!, k=pM+1, Q=4k^2+1. For0<=i<p set

    b_i=2pi+(i^2 mod p),
    d_i=M(p+i)+1,

and define

    A_p={1+Qb_i+j d_i : 0<=i<p, 0<=j<k}.

Write n=|A_p|. The finite target implemented in
compact_prime_block_mechanism is

    n=pk,
    (p-1)n^2 <= 2p |A_p+A_p|,
    every a in A_p satisfies 1<=a<=13n^2,
    every Sidon S subset A_p satisfies p|S|<n.

The universal upper bound |A+A|<=choose(n,2)+n is also implemented.
Only the prime parameter remains; no analytic prime-density or
prime-in-a-short-interval premise is present.

### Why both sides of the mechanism work

The high digit of a sum recovers the unordered pair of block addresses.
The parabola over the prime field is Sidon: sum and square sum determine
product and hence the unordered pair. The carry-separated encoding preserves
that information in ordinary integers.

The steps lie in[k,2k] and are pairwise coprime without themselves needing
to be prime. A common divisor of d_i,d_j is coprime to M and divides
j-i; since j-i divides p!=M, it must be1. Thus a collision across two
different blocks would force coordinate differences divisible by a step
larger than their possible magnitude, so those differences vanish.

This yields exactly choose(p,2)k^2 distinct cross-block sums.

Inside each block, a Sidon subset has distinct positive differences, so a
u-point subset requires choose(u,2)<=k-1. Since M>=2p for p>=3,
choose(M+1,2)>k-1. Each block contributes at most M Sidon points.
Consequently |S|<=pM=k-1, and p|S|<pk=n.

Finally b_i<2p^2 and each local coordinate is at most2k^2. The coarse bound
1+(4k^2+1)2p^2+2k^2<=13p^2k^2 proves quadratic ambient size.

Prime infinitude and the two sumset bounds yield the written structural
variant: |A_p+A_p|/choose(|A_p|+1,2) tends to1, but the relative size of
every Sidon core tends to0, within a fixed quadratic ambient interval.
The sequence/limit packaging is not itself formalized.

### Concrete controls and falsifiers

For p=3, k=19, addresses are[0,7,13], steps[19,25,31].
Exact enumeration gives57 points, maximum19344,1194 sums and1083 distinct
cross-block sums. Every Sidon core has at most18 points; the regression
checker includes a Sidon subset of size18.

The independent four-block example with k=12 has48 points,956 sums,
864 cross-block sums and an attained Sidon-core bound20.

Replacing the factorial by1 produces steps[4,5,6], and the cross collision

    13+846 = 1+858 = 859.

Replacing the prime address modulus by9 produces the address collision

    b_0+b_6 = 0+108 = 54+54 = b_3+b_3.

These failures test the exact coprimality and field assumptions.

This result does not improve the extremal constant in Erdős840.
Priority of this structural construction remains under review.
https://www.erdosproblems.com/840

## 3. Actual-multiples deficit: retain the general mechanism, kill ten

For a positive stride a and integer cut c, let

    C_c(a)=(c-c mod a, c-c mod a+a).

Let D be a finite nonempty set of strides, all0<a<=d-c.
Suppose the two actual crossing maps land in L×M and M×R.
With s=|D|,l=|L|,m=|M|,r=|R|, the target is

    2s+m <= (l+r)m+1.

The largest stride gives a distinguished first-cut row and second-cut
column. Occupied middle coordinates in the row lie at or below its first
successor; occupied middle coordinates in the column lie at or above its
second predecessor. Crossing order makes their intersection have at most
one element. Their union lies in M. Adding each full row/column to the
occupied rectangle and using the exact union/intersection cardinality
identity proves the missing-cell bound. No rank or deficit budget is assumed.

Without spacing, a separate divisibility argument proves that simultaneous
Cartesian saturation forces m<=1: a maximal-stride lattice difference
filled by a positive allowed stride must equal that maximal stride.

### Independence control and exact frontier

The relaxed profile(s,t,l,m,r,i,j,c,b)=(15,15,5,3,5,1,2,15,3)
passes the displayed midpoint/energy inequalities of PR130 but fails the
new inequality33<=31. The Lean control certifies only this failure of
implication between scalar inequalities, not an actual arithmetic example.

The general deficit does not close thirteen. The existing profile
(13,13,4,4,4,2,2,10,4) passes it:30<=33.
No through-thirteen theorem is claimed.

### Duplicate kill

The through-ten implementation was deliberately not integrated.

* PR113 already certified the exact real-window result through ten at
  aeb37a7582c010aacc34cf9e225e02cad527489c:
  https://github.com/Svyable/unsolved-math-lab/actions/runs/48981305228
* PR130 already certified through twelve at
  2b6d02a1108ce898a26bfc9c0df38b37adc6b898:
  https://github.com/Svyable/unsolved-math-lab/actions/runs/48981650054

The original2N problem was resolved by van Doorn–Li–Tang:
https://arxiv.org/html/2603.28636v1 .
Neither its port nor another ten-stride result is a novelty target here.

## Completed regression checks at this source state

Both Python scripts below ran normally and with python3 -O, with exit0 in
all four executions. Their checks use explicit exceptions, so optimization
does not remove the tests.

* check_quasi_sidon.py: factorial step certificates, prime-field address
  certificates, both finite constructions, exact sumset cardinalities,
  attained Sidon-core witnesses, and the coprimality/composite-modulus
  falsifiers. The corrected source blob is
  197e08125bd5450f83d2dec2b77949dc4f0cb8c9.
* check_two_cut.py:858991 exact crossing configurations,286840 with
  separated cuts, and four boundary/falsifier controls. Source blob
  9b1e52a8cd31d63dff4a718a570bd1a037a1da0e.

The original check.py already uses explicit exceptions. Its previous
exact-head normal/optimized success remains evidence for that unchanged
checker. None of these finite runs supplies the missing kernel build.

Additional bounded #840 prior-art review found substantial ingredient
overlap: Shkredov's higher-energy paper includes small-Sidon-core
constructions and sumset extraction bounds; Alon–Erdos1985 already supplies
bounded-multiplicity examples with sublinear Sidon cores. These kill novelty
claims for small cores alone. The exact conjunction of quadratic ambient
size, asymptotically maximal sums and vanishing relative core was not
located in this bounded review. Its priority remains unverified.

https://arxiv.org/html/2103.14670v1
https://www.tau.ac.il/~nogaa/PDFS/Publications2/An%20application%20of%20graph%20theory%20to%20additive%20number%20theory.pdf

## Licence and promotion boundary

All research is consolidated in the existing draft PR. No main-branch merge,
Palomar registration or external message has been made.

No new licence is asserted. Classical mathematical statements and independently
written Lean proofs are distinguished from copying source prose or proof code.
The Hexagon shape is attributed; the author preprint declares CC BY4.0.
The arXiv perpetual distribution licence is not treated as a code-reuse licence.

Promotion requires the final exact-head workflow, standard-axiom reports and
review of the precise declarations. Written mathematics, finite checks,
an earlier local build and a pending CI run remain separate evidence states.
