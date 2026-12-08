# Exact small-prime expansion and generating-product Brun truncation

**Status: written proof, self-checked; not Lean-checked or externally refereed.** Ordinary legal-extension sieve (not the extra saturation update). No upstream PR, priority claim, or solution of #1103. Follow-up to DENSITY-ADAPTIVE-TAIL-TRANSFER.md. Inputs: Theorem G and REFEREE-GAP.md at b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857.

## 1. Result

Let A be a nonempty size-k positive squarefree-sum seed (including diagonals), M=max A, K=k+1, z=ceil(sqrt(2K)), w=4K, s=z/log z. At odd p write F_p={0} union (-A mod p^2), f_p=|F_p|, g_p=f_p/p^2. Define

    B = prod_{3<=p<=z} min(1+f_p,p^2-f_p),
    delta_0 = prod_{3<=p<=z} (1-g_p),
    Pi = prod_{z<p<=w} (1-g_p),
    Delta = delta_0 Pi,
    Phi = sum_{z<p<=w} f_p,
    lambda = sum_{z<p<=w} g_p.

All prime-indexed products and sums are over primes. Let m_old be the least positive odd integer >=e^2 lambda+3 (as in Theorem G). Let m_gen be the least positive odd integer for which

    6^(m_gen+1) >= 8 prod_{z<p<=w}(1+6g_p)/Pi.

Set m=min(m_old,m_gen), R_* = sum_{j=0}^{m+1} Phi^j/j!, E=B R_*. Let R denote the old R with m_old in place of m, and W=prod_{p<=z}p^2.

For every integer X>=M there is a legal next term in (X,X+H] with

    H <= exp(O(s)) (B R_* + 1 + X^(1/3)).

The implied constant is absolute. In particular R_*<=R and B<=W/4. This removes W entirely from the coefficient of X^(1/3), and eliminates the W^(3/2) auxiliary term of the previous tail transfer. The small-prime expansion cost B is explicit and is charged only once, in the additive error. It is not claimed to vanish in the worst case.

Furthermore, uniformly over all seeds as k->infinity,

    log R_* <= (24/5+o(1)) z,
    log E <= (34/5+o(1)) z,

and hence

    L(A)-M <= exp((34/5+o(1))z) + exp(O(s))(1+M^(1/3)).

One can replace 34/5 by the sharper constant
2+3[2pi/sqrt(3)+sqrt(2)atanh(1/sqrt(2))-log 8]/log 6,
approximately 6.679101. The 34/5 bound is a convenient rational upper bound. The original worst-case R budget alone satisfies log R=(3e^2/2+o(1))z, approximately 11.083584 z, on the dense profiles of REFEREE-GAP.md §3. This comparison is with the pinned original budget, not with every possible optimization of a CRT-based sieve.

## 2. Exact expansion: no fixed small-prime CRT class

All elements of A are odd and agree mod 4, say b. Keep only x=b mod 4 fixed. At every odd small prime p<=z the exact allowed indicator has two expansions:

    1_allowed = sum_{r allowed} 1_{x=r mod p^2}
              = 1 - sum_{r forbidden} 1_{x=r mod p^2}.

Choose the one with fewer terms; its coefficient l1 norm is min(1+f_p,p^2-f_p). The product of these expansions has at most B terms with coefficients +/-1. Every term specifies at most one residue per small prime.

For J a subset of the core primes z<p<=w, also impose x mod p^2 in F_p for each p in J. Expanding those hit indicators multiplies the l1 norm by prod_{p in J} f_p. Each term is one CRT class. Thus in any integer window (X,X+H], the count with the mod-4 condition, all small primes passed, and all J hits is

    (H/4) delta_0 prod_{p in J}g_p + error,
    |error| <= B prod_{p in J} f_p.

With the additional condition x=c mod q^2 at ANY prime q>w and any residue c the corresponding count is

    (H/(4q^2)) delta_0 prod_{p in J}g_p + error,
    |error| <= B prod_{p in J}f_p.

This follows from the same CRT count with q^2 in the modulus of every expanded term; coprimality holds and each rounding error is at most one. There is no loss depending on q and no assumption Wq^2<=H. The main term uses the true small-prime density rather than 1/W. This is the precise conditioned estimate.

## 3. Generating-product truncation

Write e_j(g) for the elementary symmetric sums of core probabilities. The nonnegative coefficients of prod(1+6g_p) immediately give

    e_j(g) <= 6^(-j) prod(1+6g_p).

Hence for j=m_gen+1,m_gen+2 the right side is <=Pi/8. The old choice m_old also gives e_j(g)<=Pi/8 for its two indices by the pinned proof. Since m is one of those two certified choices, its indices satisfy the same inequalities.

Apply odd and even Bonferroni to the counts in §2. Let S be the count passing all primes through w (and mod 4); let S(q,c) include the additional q^2 class. Then

    S >= (7/8) H Delta/4 - E,
    S(q,c) <= (9/8) H Delta/(4q^2) + E.

Indeed sum_{j<=m+1}e_j(f)<=R_*. Both estimates are pointwise in the window and uniform in q,c. The exact small-prime expansion has been performed BEFORE the Bonferroni sums; there is no separate error estimate per allowed CRT phase.

## 4. Transfer to the infinite sieve

Put D=4/Delta, Y=ceil(32K/Delta), and T=ceil(max(128K/Delta,(X+H)^(1/3))). Then T>=Y>=w.

For w<q<=Y use the conditioned upper estimate. Since K sum_{q>w}q^(-2)<=1/4, the total loss is at most

    (9/32)H/D + K E pi(Y).

For Y<q<=T raw CRT counting in the mod-4 class gives at most H/(4q^2)+1 per forbidden residue. Total loss <=H/(32D)+KT.

For q>T we can now discard mod 4 without an exponential cost. Every violation means q^2 divides one of K forms x+c, c in {0} union A, with 0<=c<=X. Write x+c=m q^2, 1<=m<=(X+H+c)/T^2. For each m the interval of possible q has length at most H/sqrt((X+H+c)m). Summing this length plus 1 over m gives at most

    2H/T + (X+H+c)/T^2

pairs per form. (We include composite q, which only increases the bound.) Thus the far loss is <=H/(16D)+2K(X+H)^(1/3).

Subtracting the three losses from S gives the legal count >=

    H/(2D) - A0 - 3K(X+H)^(1/3),

where A0=E(1+K pi(Y))+128K^2/Delta+K, using T<=128K/Delta+(X+H)^(1/3)+1.

The sufficient H=ceil(8D A0+24DK X^(1/3)+(24DK)^(3/2)) makes the three error terms, after using (X+H)^(1/3)<=X^(1/3)+H^(1/3), each at most H/(8D). There is therefore a legal term. Since g_p<=(p^2+1)/(2p^2)<=5/9 at odd p, the small-prime product delta_0^(-1) is exp(O(pi(z))). For the remaining primes sum g_p<=K sum_{p>z}p^(-2)=O(s). Consequently Delta^(-1), K, Y, D are exp(O(s)), proving the profile-sensitive bound in §1.

## 5. Uniform asymptotic constants

Use the prime number theorem (https://dlmf.nist.gov/27.12) and the fixed test function

    F(t)=log((1+3/t^2)/(1-1/(2t^2)))  (t>=1).

Since K/z^2<=1/2 and F is positive,

    log[prod_{z<p<=w}(1+6g_p)/Pi]
      <= sum_{p>z} F(p/z)
      = (I+o(1))s,

where I=int_1^infty F(t) dt. For clarity, the PNT implies convergence of the scaled prime-counting measures on each fixed [1,U], and the remaining tail is O(s/U) by F(t)=O(t^-2) and Chebyshev partial summation. Taking U->infinity proves the displayed asymptotic.

Integration by parts gives

    int_1^infty log(1+a/t^2) dt
      = -log(1+a)+2 sqrt(a) atan(sqrt(a))       (a>0),

and for 0<a<1,

    int_1^infty -log(1-a/t^2) dt
      = log(1-a)+2 sqrt(a) atanh(sqrt(a)).

With a=3 and a=1/2 respectively,

    I = 2pi/sqrt(3)+sqrt(2)atanh(1/sqrt(2))-log 8
      = 2.794607667... .

In particular I < (8/5)log 6. This strict inequality can be established without floating-point assumptions: use pi<22/7, sqrt(3)>173/100, sqrt(2)atanh(1/sqrt(2)) = sum_{j>=0}2^(-j)/(2j+1) <=1573/1260, log 6>89/50 and log 2>69/100 (from the positive series 2 sum_{j>=0} ((x-1)/(x+1))^(2j+1)/(2j+1), taking five terms for x=6 and two for x=2). These bounds give I < 4400/1211+1573/1260-207/100 < (8/5)(89/50).

It follows that m<=m_gen<=(8/5+o(1))s (indeed m_gen<=(I/log 6+o(1))s). Since Phi<=K pi(w)=O(k^2/log k), take a deterministic truncation bound m_bar=ceil((8/5+epsilon)s)+2 for any fixed epsilon>0 and a deterministic Phi_bar=C k^2/log k for sufficiently large k. Monotonicity bounds R_* by sum_{j<=m_bar+1}Phi_bar^j/j!, whose terms are increasing for large k. Stirling gives log of the bound <= (m_bar+1)log(e Phi_bar/(m_bar+1))+O(log m_bar). As log(Phi_bar/(m_bar+1))=(3+o(1))log z, this is <=(24/5+3epsilon+o(1))z. Let epsilon->0. Using I/log 6 instead of 8/5 gives the sharper constant stated above. Finally log B<=2 sum_{p<=z}log p=(2+o(1))z.

The comparison with the old worst-case budget follows from the realizable profiles in REFEREE-GAP.md §3 with f_p=K for every z<p<=w: lambda~K/(z log z)~s/2, Phi~K w/log w, m_old~e^2 s/2, so the same Stirling estimate (now upper and lower) gives log R~(3e^2/2)z. The original W has log W~2z. This is a comparison of explicit sufficient bounds, not a claim about the true minimal gap or actual discrepancy.

## 6. Finite replay (executed; not evidence needed for proof)

The following tests the exact mixed moment estimate in §2 on a genuine seed, with and without the additional prime-square class. No finite counterexample is asserted.

```python
from fractions import Fraction as F
from math import isqrt, prod
from itertools import combinations
A=[1,5,21,37,41,65,73,101]
k=len(A); K=k+1; z=isqrt(2*K-1)+1; w=4*K
assert all(all((a+b)%(p*p) for p in range(2,isqrt(a+b)+1))
           for a in A for b in A)
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
P=[p for p in range(3,z+1) if prime(p)]
C=[p for p in range(z+1,w+1) if prime(p)]
def forbidden(p):
    return {0}|{(-a)%(p*p) for a in A}
B=prod(min(1+len(forbidden(p)),p*p-len(forbidden(p))) for p in P)
alpha=prod(F(p*p-len(forbidden(p)),p*p) for p in P)
cases=0
for X,H in [(101,1000),(150,3000),(300,9000)]:
    for J in [(), *[(p,) for p in C], *combinations(C[:4],2)]:
        for q,c in [(None,0),(37,0),(37,1),(41,(-A[-1])%(41*41))]:
            actual=sum(x%4==1
                       and all(x%(p*p) not in forbidden(p) for p in P)
                       and all(x%(p*p) in forbidden(p) for p in J)
                       and (q is None or x%(q*q)==c)
                       for x in range(X+1,X+H+1))
            main=F(H,4*(1 if q is None else q*q))*alpha*prod(
                F(len(forbidden(p)),p*p) for p in J)
            bound=B*prod(len(forbidden(p)) for p in J)
            assert abs(actual-main)<=bound
            cases+=1
print("actual seed",A,"small primes",P,"B",B,"mixed moment tests",cases)
```

Executed output: actual seed [1, 5, 21, 37, 41, 65, 73, 101] small primes [3, 5] B 36 mixed moment tests 180.

## 7. Limitations and next target

This is a real removal of the single-class CRT loss in the M-dependent term, and a reduction of the worst-case exponential constant in the additive term. It is NOT a proof of exp(O(s))(1+M^theta) for all seeds: B R_* can still have logarithm Theta(z), and the additive term remains a bottleneck when log M=o(z). The Fourier and short-modulus barriers are respected: the expansion contains long CRT moduli and the error budget is not exp(O(s)).

For any fixed theta>1/3 and epsilon>0, the target bound now follows in the explicit regime log M >= ((34/5+epsilon)/theta)z. This is a sufficient regime, not a necessity. A more meaningful future target is to improve the joint expansion l1 budget or replace its use by a relative interval count on the genuinely hard small-M seeds. The previous audit's arbitrary finite-profile realizability construction has no controlled M, so it does not demonstrate worst-case discrepancy in that hard regime. No quantitative claim about those seeds is made here.
