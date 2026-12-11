# Fang averaged-difference / endpoint ownership stress test

2026-12-10. Exact finite replay and conditional moment comparison; no Lean certification, no improved Sidon coefficient, no claim of novelty. Isolated follow-on from #38 head d3814c1b4736ba84490a3a260f0a5e7192706eed.

## Target (unchanged)

One fixed epsilon > 0 and one N0 such that every integer Sidon subset of [1,N] has size at most sqrt(N)+(2sqrt(2)/3-epsilon) N^(1/4) for all N>=N0. A profile-class D-gap and inverse completeness are distinct obligations. Neither alone establishes this target.

Source: [MathLab, Chengyi Fang (research sponsor), Difference constraints, rigidity, and windows for finite Sidon sets, December 10, 2026](https://hexagonmath.org/pdf/2612.01079v1), pp. 2–6, Theorems 2.1, 2.4–2.5. AI-assisted lead, not independent verification of the entire paper.

## 1. Exact first-moment obstruction

The short exact block family has m blocks of length L=m^2(m-1)+1, N=mL, exactly m marks in each, K=m^2. Each block is sampled uniformly, independently. The one-block pair inclusion probability is m(m-1)/(L(L-1))=1/(mL); cross-block probability is m^2/L^2. Counting site pairs at distance d gives E R(d)=1-d/L^2 for 1<=d<=L and (N-d)m^2/L^2 for L<=d<N. Both expressions agree at L and are <=1. This is an expectation, not a pointwise cap.

For m=2, exact enumeration of the 100 support sets gives 34 Sidon and 66 non-Sidon. The expected histogram is (24,23,22,21,20,16,12,8,4)/25. More strongly, the following rational law on nine non-Sidon block samples reproduces that entire histogram, with denominator 8000:

| A | Weight numerator |
|---|---:|
| 1,2,7,8 | 928 |
| 1,2,9,10 | 191 |
| 1,3,6,8 | 1593 |
| 1,3,7,9 | 1194 |
| 1,4,7,10 | 438 |
| 1,5,6,9 | 984 |
| 1,5,6,10 | 651 |
| 2,5,6,9 | 1128 |
| 4,5,6,7 | 893 |

All weights positive, sum 8000, all samples have two marks per block and a repeated positive difference. The replay checks each integer histogram equality. This is a finite convex-hull obstruction, not an asymptotic all-non-Sidon law.

## 2. Endpoint-ownership stress test

Use the m=3 block law in zero-based coordinates (N=57, L=19), sample

    A = {0,1,15,19,22,28,43,54,56}.

Three marks per block; positive probability under the law. With width w=8, left {0,1}, right {54,56}, bulk {15,19,22,28,43}. Under the definitions in OWNERSHIP-ESCAPE-DICHOTOMY.md, I={1,2}, C={1,2,3,4}, Esc={3,4}. Every internal distance, seam complement and corresponding physical long distance has exactly one owner in the whole sample.

- Seam d=4, labels (1,54), bulk owner (15,19), alternate pair lengths 18 and 39.
- Seam d=3, labels (0,54), bulk owner (19,22), alternate pair lengths 22 and 35.

Each alternate length has a unique owner and the partner lengths sum to 57. The two edges compose into 15 -> 19 -> 22 of voltage 7, whose owner is unique. The exact escape scalar inequality holds. No nondegenerate rectangle of paths exists in this two-edge fixture.

Nevertheless R(13)=2, R(15)=2, R(21)=2, R(28)=3. Thus checking uniqueness only on these observed ownership distances plus the finite escape inequality and the tested path does not separate all non-Sidon samples. The full Sidon hypotheses of the proven ownership lemmas fail; this is not a counterexample to those lemmas. It is also not a saturation-profile or full cover-zero counterexample. Exact cover-zero contract not recovered; do not label it as tested. The block-law coefficient is 1/2, below the target ceiling. The weighted missing differences and the endpoint/moving-window inverse conditions must be tested jointly before a profile-level no-go claim.

## 3. Fang moment bound versus the project's D

In the short-band ledger, the nonnegative missing-weight defect uses W_M(d)=(4M/3)(1-d/M)^2(2+d/M) for 0<d<M. Fang's Theorem 2.5 uses a different statistic: D_F=(k/2-#{1<=h<=H: qh absent})_+; Theorem 2.4 uses the sum of squares of the first floor(k/2) missing multiples (indices h_i). These are not the same D under a scalar normalization: the former is a capped count deficit, the latter is a quantile moment; the project's weight decreases to zero at M and ignores all larger distances.

Conditional comparison (q=1 only): assume the written all-scale missing-distance law of OWNERSHIP-ESCAPE-DICHOTOMY.md under Umaru saturation, with positive missing counts divided by sqrt(N), scaled d/M, M~sqrt(2)N^(3/4). Its density is U(t-1), zero below 1 and exp(t-1) on (1,2). The first k/2 missing positive differences therefore reach t*=1+log(3/2): the cumulative mass there is 1/2. Quantile convergence follows from vague convergence on compact intervals and the strictly increasing continuous cumulative distribution near t*. Truncating at t* +/- delta and squeezing the square moment gives

    sum_(i<=floor(k/2)) h_i^2 / N^2 -> 2 int_1^t* t^2 exp(t-1) dt
      = 1 + 3 log(3/2)^2.

Consequently the q=1 right-hand side of Fang 2.4 divided by N^(1/4) tends to 4/3^(3/4)*(1+3 log(3/2)^2)^(1/4), about 1.93976, well above 2sqrt(2)/3. This particular scalar bound is compatible with the proposed saturation profile. No claim about all q, refined smoothing, or the independent truth of the conditional all-scale reconstruction. The raw missing moment is a useful cross-check, not the uniform D-gap.

## 4. Disposition

The exact replay is fang-averaged-ownership-replay.cjs, run with Node; integer assertions also executed in the authoring JS runtime. No Lean build. Prioritize an arithmetic separator coupling the complete prescribed profile, short-distance deficit, and ownership relations not already forced by the pair histogram. Do not build a larger cover based only on first moments or the two-edge capacity conditions. Next: recover the exact cover-zero predicate and test it on this fixture, then seek a family satisfying the full profile relaxation, or prove that the profile itself excludes it. The D-gap and inverse-completeness obligations remain open.
