# Removing the fixed CRT loss: two-block sieve and density-adaptive tail

**Status:** written proof, self-checked; not Lean-checked, externally refereed, or a solution claim. Applies to ordinary legal one-point extensions, not the stronger simultaneous saturation update. Continues [MODULUS-CUTOFF-BARRIER.md](MODULUS-CUTOFF-BARRIER.md) on the isolated research branch. Both original pinned inputs are linked in that note. Dot's interval-counting work is untouched.

## 1. Result

Let A be a nonempty size-k set of positive integers with every sum in A+A squarefree (including diagonals), M=max A. Uniformly for integer X>=M, there is a legal extension in (X,X+H] with

    H <= exp((8 sqrt(2)+o(1)) sqrt(k))
         + exp(O(sqrt(k)/log(k+2))) (1+sqrt(X)).

All constants and the o(1) are uniform over seeds. In particular the desired target with theta=3/4 holds when M>=exp(16 sqrt(k)), after increasing the absolute constant for bounded k. This does not settle smaller M.

Three changes: retain only the mod-4 class; split the remaining sieve into two prime ranges to reduce the absolute rounding budget; and stop applying conditioned estimates to sufficiently large tail primes, so R enters the sufficient H linearly rather than quadratically. The new worst-case log R is at most (8 sqrt(2)+o(1)) sqrt(k), strictly below the original audit's worst-case (3/2)e^2 sqrt(2) sqrt(k). This is a worst-case comparison, not a claim of pointwise domination of the old R for every seed. The exponential order of the additive term remains sqrt(k).

## 2. Definitions and exact finite bounds

Write K=k+1, w=4K. For each odd prime p let F_p={0} union (-A mod p^2), f_p=|F_p|, g_p=f_p/p^2. The local opposite-pair condition gives

    f_p <= min(K,(p^2+1)/2),  g_p <= 5/9.

All a in A are odd and equal mod 4, so fix that single residue b mod 4. A candidate x>X is legal iff it is in this class and avoids every odd-prime F_p.

Let y=min(w,sqrt(K) log^2(K+2)), and divide odd primes <=w into P_1={p<=y} and P_2={y<p<=w}. For i=1,2 set

    lambda_i=sum_{p in P_i} g_p,
    Pi_i=product_{p in P_i}(1-g_p),
    Phi_i=sum_{p in P_i} f_p,
    m_i=least odd integer >=4 lambda_i+20,
    R_i=sum_{j=0}^{m_i+1} Phi_i^j/j!,
    Pi=Pi_1 Pi_2, R=3 R_1 R_2.

Empty blocks have lambda_i=Phi_i=0, Pi_i=R_i=1. The function -log(1-u)/u increases for 0<u<1 and its value at 5/9 is less than 3/2. Thus Pi_i>=exp(-1.5 lambda_i). For j=m_i+1 or m_i+2, the elementary symmetric sum satisfies

    e_j(g) <= (e lambda_i/j)^j
           <= exp(-(log 4-1)(4 lambda_i+20))
           <= Pi_i/100,

since 4(log 4-1)>1.5 and 20(log 4-1)>log 100. If lambda_i=0 this is immediate.

Define for each block the odd lower and adjacent even upper Bonferroni polynomial, evaluated at forbidden-event indicators:

    L_i=sum_{J subset P_i, |J|<=m_i} (-1)^|J| prod_{p in J} 1_{F_p},
    U_i=sum_{J subset P_i, |J|<=m_i+1} (-1)^|J| prod_{p in J} 1_{F_p}.

With I_i the exact block survivor indicator, L_i<=I_i<=U_i, U_i>=0. Use the combined polynomials

    U=U_1 U_2,
    L=L_1 U_2+U_1 L_2-U_1 U_2.

They satisfy L<=I_1 I_2<=U: indeed U_1 U_2-I_1 I_2=(U_1-I_1)U_2+I_1(U_2-I_2) <= (U_1-L_1)U_2+U_1(U_2-L_2). No positivity of the L_i is assumed.

Under the independent reference law with local forbidden probabilities g_p, the expectation of U_i is between Pi_i and 1.01 Pi_i, and E(U_i-L_i)=e_{m_i+1}(g)<=0.01 Pi_i. Independence across blocks implies

    E U <= (1.01)^2 Pi <= 1.03 Pi,
    E L >= Pi-2(0.01)(1.01)Pi >= 0.97 Pi.

## 3. Uniform interval counts, including a larger-prime-square condition

Let I=(X,X+H], X>=M integer, H positive integer. For any prime q>w and any c mod q^2, impose optionally x=c mod q^2 in addition to x=b mod 4. Write D=4 without that condition and D=4q^2 with it. All moduli are pairwise coprime. Each monomial indexed by J counts

    (H/D) product_{p in J} g_p + error,
    |error| <= product_{p in J} f_p,

by CRT and one unit of interval rounding per residue tuple. This is valid for every H, even D>H. The total absolute rounding budget in a product of two truncated polynomials is at most R_1 R_2, because sum_{|J|<=m_i+1} product f_p <= R_i. Summing three products for L gives at most R=3 R_1 R_2. Hence the unconditioned number S of candidates in the mod-4 class passing all odd primes <=w, and the corresponding conditioned count S(q,c), obey

    S >= 0.97 H Pi/4 - R,
    S(q,c) <= 1.03 H Pi/(4q^2) + R.

In fact both lower and upper estimates hold in either setting with denominator D. The conditioning does not change R or Pi. This uses higher-order moduli and is not contradicted by the low-modulus barrier.

## 4. Density-adaptive tail: avoid squaring R

Set V=ceil(16K/Pi), so V>=w. For w<q<=V use the conditioned upper bound and union over at most K forbidden classes per q. Since K sum_{q>w} 1/q^2 <= K/w=1/4, the number of losses there is at most

    1.03 H Pi/16 + K V R.

For q>V abandon the conditioned sieve entirely and count each forbidden class inside x=b mod 4 directly. Each contributes <=H/(4q^2)+1. A relevant q has q^2<=2(X+H), because x+a and 2x are positive and at most 2(X+H). Thus the remaining losses are at most

    K H/(4V) + K sqrt(2(X+H))
    <= H Pi/64 + K sqrt(2(X+H)).

No assumption about conditional independence is used in this far tail. Subtracting the two estimates from S and using 0.97-1.03/4-1/16>1/2, the number of legal extensions is greater than

    H Pi/8 - (1+KV)R - K sqrt(2(X+H)).

A sufficient integer H is the ceiling of

    48(1+KV)R/Pi
    + (48 sqrt(2) K/Pi)^2
    + 48 sqrt(2) K sqrt(X)/Pi.

Indeed each of (1+KV)R, K sqrt(2H), K sqrt(2X) is then <=H Pi/48, yielding a count greater than H Pi/16. Unlike the original tail treatment, R is not squared and no R multiplies sqrt(X). The price V is controlled solely by density, not by R.

## 5. Uniform asymptotics and comparison with the old budget

The prime number theorem and partial summation give pi(s)~s/log(s), sum_{p>s}1/p^2~1/(s log s). With z=ceil(sqrt(2K)) and lambda=lambda_1+lambda_2,

    lambda <= (1/2) pi(z) + (1/2) sum_{p<=z} p^(-2)
              + K sum_{p>z} p^(-2)
           <= (2 sqrt(2)+o(1)) sqrt(k)/log k.

Consequently log(1/Pi)=O(sqrt(k)/log(k+2)) and log V=O(sqrt(k)/log(k+2)). The latter includes the polynomial factor K.

For large k, y=sqrt(K) log^2(K+2)<w. Hence

    lambda_2 <= K sum_{p>y} p^(-2) = o(sqrt(k)/log k),
    Phi_1 <= K pi(y) <= k^(3/2+o(1)),
    Phi_2 <= K pi(w) <= k^(2+o(1)),
    m_1+1 <= (8 sqrt(2)+o(1)) sqrt(k)/log k,
    m_2+1 = o(sqrt(k)/log k).

To justify the uniform R_1 estimate even if actual lambda_1 is tiny, dominate R_1 by the truncated exponential sum with deterministic upper caps N=(8 sqrt(2)+o(1)) sqrt(k)/log k (rounded up) and B=K y for Phi_1. For large k, B>N, so the terms B^j/j! are increasing up to N. Using N!>=(N/e)^N,

    log R_1 <= log(N+1)+N log(eB/N)
            <= (8 sqrt(2)+o(1)) sqrt(k).

For R_2 the crude bound log R_2 <= log(m_2+2)+(m_2+1) log(max(1,Phi_2))=o(sqrt(k)) suffices. Therefore log R<= (8 sqrt(2)+o(1)) sqrt(k). Substitution in section 4 proves section 1, including the target-scale coefficient of sqrt(X).

For comparison, the original audit realizes genuine seeds with f_p=K on z<p<=w. There lambda_old~sqrt(2) sqrt(k)/log k and Phi_old~4 k^2/log k. The original m_old is asymptotic to e^2 lambda_old. Its defined R_old includes Phi_old^m_old/m_old!, giving

    log R_old >= ((3/2)e^2 sqrt(2)+o(1)) sqrt(k).

In fact the matching upper estimate for this profile follows from increasing terms and Stirling. The leading coefficients for log R are about 11.314 (new uniform upper) versus 15.674 (old genuine-seed budget). This compares budgets, not actual discrepancy. Since 8 sqrt(2)<12, for M>=exp(16 sqrt(k)) the additive term is <= M^(3/4) for all sufficiently large k; sqrt(M)<=M^(3/4). Thus theta=3/4 works in that large-M range.

## 6. Replay (computed, not a proof)

Exhaustive finite check of the combined pointwise inequalities for four degree pairs and forbidden-event counts 0..70 in both blocks. Executed locally, all passed. No seed or interval witness is claimed.

```python
from math import comb

for m1,m2 in [(1,1),(3,5),(21,25),(31,35)]:
    def weights(j,m):
        lo=sum((-1)**h*comb(j,h) for h in range(min(j,m)+1))
        return lo,lo+comb(j,m+1)
    for a in range(71):
        for b in range(71):
            l1,u1=weights(a,m1); l2,u2=weights(b,m2)
            assert l1<=int(a==0)<=u1 and l2<=int(b==0)<=u2
            assert l1*u2+u1*l2-u1*u2<=int(a==b==0)<=u1*u2
    print("two-block pointwise:",m1,m2,"passed")
```

Also reran the previous note's exact Fraction replay locally, with its stated ratios 0 and 3.

## 7. Remaining weakness (not proved)

The fixed CRT loss is gone without a larger worst-case rounding budget, and conditioning is explicit. The only remaining exp(Theta(sqrt(k)))-scale *upper-budget* contribution is the additive R term; no lower bound on this revised R or on the actual interval discrepancy is claimed here. The low-modulus obstruction still applies to pointwise lower weights. It is now sufficient to find a different lower/upper count with target-scale additive error, or an argument handling M<exp(16 sqrt(k)) without requiring such a uniform interval estimate. The stronger simultaneous saturation variant may have g_p near one; the bound g_p<=5/9 does not apply to it. No claim about saturation or novelty is made.
