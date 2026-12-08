# Balanced head sieve and complementary-square-divisor tail

**Status:** written proof, self-checked; not Lean-checked, independently refereed, or a solution of Erdős #1103. Follows [TWO-BLOCK-DENSITY-TAIL.md](TWO-BLOCK-DENSITY-TAIL.md) and [MODULUS-CUTOFF-BARRIER.md](MODULUS-CUTOFF-BARRIER.md). Ordinary legal extensions only, not simultaneous saturation. No upstream PR.

## 1. Result

For every size-k nonempty positive integer seed A with A+A squarefree (diagonals included), M=max A, and integer X>=M, an extension exists in (X,X+H] with

    H <= exp((4 sqrt(e+1)+o(1)) sqrt(k))
         + exp(O(sqrt(k)/log(k+2))) (1+X^(1/3)).

The o(1) and constants are uniform in the seed and X. This improves both the 8 sqrt(2) additive upper-budget coefficient and the 1/2 position exponent of the previous note. It does not remove the remaining sqrt(k) order. The new argument combines a balanced exact head (ALL allowed CRT classes, not one) and two sparse Bonferroni blocks with a complementary-divisor tail.

## 2. A complementary-divisor counting lemma (independent of the sieve)

Let N>=0 and H>0 be integers and U>=1 real. Let T count pairs of positive integers (q,j), q>U, with N<j q^2<=N+H. Write Y=N+H. Then

    T <= 2H/U + Y/U^2.

Proof. For each fixed j<=Y/U^2 the q lie in an interval of length

    sqrt(Y/j)-sqrt(N/j)
    = H/(sqrt(j)(sqrt(Y)+sqrt(N)))
    <= H/(sqrt(jY)).

The count of integers in an interval of length l is at most l+1. Sum over j<=Y/U^2 and use sum_{1<=j<=J} j^(-1/2)<=2 sqrt(J), also valid when J=0. This gives the stated bound. In particular the bound holds with q restricted to primes. No assumption about the congruence or the seed is needed. QED.

Corollary. For integer V>=1, the number of pairs (q,j) with q prime >V and N<j q^2<=N+H is at most

    3H/V + 2Y^(1/3).

Take U=max(V,Y^(1/3)). For V<q<=U count directly, at most H sum_{q>V} q^(-2)+#primes in (V,U] <= H/V+Y^(1/3). Indeed if U=V the range is empty, otherwise U=Y^(1/3). For q>U apply the lemma, using U>=V and U>=Y^(1/3). QED.

This replaces the previous unconditional rounding count of order sqrt(Y). It does not claim that any individual residue class has this sharper bound; it is an aggregate bound for actual square divisibility of positive integer translates.

## 3. Sieve definitions

Use K=k+1, w=4K, F_p={0} union {-a mod p^2:a in A}, f_p=|F_p|, g_p=f_p/p^2 for odd primes. By the opposite-pair argument f_p<=min(K,(p^2+1)/2), g_p<=5/9. All seed elements agree in one odd class b mod 4; retain this single class.

Set alpha=e+1, t=sqrt(alpha), h=t sqrt(K), y=max(h,min(w,sqrt(K) log^2(K+2))). For K>=2 one has h<w. Partition odd primes <=w into P_0={p<=h}, P_1={h<p<=y}, P_2={y<p<=w}. Write Pi_i=product_{p in P_i}(1-g_p), Pi=Pi_0 Pi_1 Pi_2. Let

    J0=product_{p in P_0} (p^2-f_p)

be the number of allowed head tuples, a positive integer (empty product 1). Keep all J0 tuples. In particular the main-term density contributed by the head is Pi_0, not the reciprocal of its full period.

For i=1,2 set lambda_i=sum g_p, Phi_i=sum f_p over P_i, m_i=least odd integer >=alpha lambda_i+20, R_i=sum_{j=0}^{m_i+1} Phi_i^j/j!, R=3 J0 R_1 R_2 (0^0=1). Since p>h, g_p<1/alpha. The monotonicity of -log(1-g)/g gives

    -log(1-g_p) <= c g_p,
    c=alpha log(alpha/(alpha-1))=alpha(log(alpha)-1).

For j=m_i+1 or m_i+2, e_j(g)<=(e lambda_i/j)^j <= exp(-c lambda_i-20(log(alpha)-1)) <= Pi_i/100, using 20 log(1+1/e)>log 100. If lambda_i=0 then these symmetric sums vanish. Thus the two-block Bonferroni construction in the previous note applies: L_i odd truncation, U_i next even truncation, L=L_1 U_2+U_1 L_2-U_1 U_2 and U=U_1 U_2. Pointwise L<=I_1 I_2<=U, where I_i is the exact survivor indicator. Under the independent product law, E L>=0.97 Pi_1 Pi_2 and E U<=1.03 Pi_1 Pi_2.

## 4. Conditioning remains explicit

Let I=(X,X+H]. In addition to x=b mod 4, optionally impose x=c mod q^2 for an arbitrary prime q>w and residue c. Let D=4 or 4q^2 accordingly. Retain all head tuples. For a monomial indexed by a subset J of P_1 union P_2, there are precisely J0 product_{p in J} f_p disjoint CRT classes, each counted with absolute rounding error <=1. Its expected count is

    H Pi_0/D * product_{p in J} g_p,

and its absolute error <=J0 product_{p in J} f_p. The sum of the absolute errors for L or U is at most R by the same elementary symmetric bound as before. Therefore, for S the unconditioned survivor count and S(q,c) the conditioned count,

    S >= 0.97 H Pi/4 - R,
    S(q,c) <= 1.03 H Pi/(4q^2) + R.

Both inequalities in fact hold with denominator D in either setting. No extra q-dependent error is hidden in R. The head enumeration uses a long period, and so is outside the low-modulus barrier; its cost is explicitly included in R through J0.

## 5. Tail and positivity

Choose V=ceil(96K/Pi), an integer >=w. For w<q<=V, sum the conditioned upper bound over the <=K forbidden classes. The loss is at most

    1.03 H Pi/16 + K V R.

Here K sum_{q>w} q^(-2)<=1/4. For q>V, every offending prime divides one of x+a, a in A union {0}, by its square (odd q, so q^2|2x iff q^2|x). Apply the complementary-divisor corollary separately with N=X+a, upper endpoint <=2(X+H), dropping all mod-4 and smaller-prime constraints. The loss is at most

    3K H/V + 2K [2(X+H)]^(1/3)
    <= H Pi/32 + 2K [2(X+H)]^(1/3).

In particular the error bound remains valid regardless of correlations between the tail and the earlier sieve. The number of legal terms is strictly greater than

    H Pi/8 - (1+KV)R - 2*2^(1/3) K (X^(1/3)+H^(1/3)).

Indeed 0.97/4-1.03/16-1/32>1/8, and the cube root is subadditive. An explicit sufficient H is the ceiling of

    48(1+KV)R/Pi
    + (96*2^(1/3) K/Pi)^(3/2)
    + 96*2^(1/3) K X^(1/3)/Pi.

Each of the three error terms is then at most H Pi/48, giving more than H Pi/16 survivors. R enters linearly. All factors other than R and X^(1/3) are controlled at the target scale below.

## 6. Why the head/medium coefficient balances

As in the previous note the global envelope g_p<=min(K/p^2,1/2+1/(2p^2)) yields lambda_total=O(sqrt(k)/log(k+2)) by the prime number theorem and partial summation. Since g_p<=5/9, log(1/Pi)=O(sqrt(k)/log(k+2)) and log V=O(sqrt(k)/log(k+2)).

As k tends to infinity, h=t sqrt(K), y=sqrt(K) log^2(K+2), w=4K. PNT gives

    log J0 <= 2 sum_{p<=h} log p <= (2t+o(1)) sqrt(k);
    lambda_1 <= K sum_{p>h} p^(-2)
             <= (2/t+o(1)) sqrt(k)/log k;
    lambda_2 <= K sum_{p>y} p^(-2)
             = o(sqrt(k)/log k).

Uniformly Phi_1<=K y=k^(3/2+o(1)), Phi_2<=K w=O(k^2). Thus m_1+1<=(2alpha/t+o(1)) sqrt(k)/log k and m_2+1=o(sqrt(k)/log k). For R_1 dominate by deterministic upper caps for Phi_1 and m_1+1, using the largest term of the exponential sum and N!>=(N/e)^N as in the previous note. This gives

    log R_1 <= (2alpha/t+o(1)) sqrt(k),
    log R_2 = o(sqrt(k)).

Consequently

    log R <= (2t+2alpha/t+o(1)) sqrt(k)
          = (4 sqrt(e+1)+o(1)) sqrt(k).

This equality balances the cost of retaining all head classes against the remaining truncation degree, at t=sqrt(alpha). The sufficient choice alpha=e+1 makes the depth criterion match the worst forbidden fraction at the split: alpha(log(alpha)-1)= -alpha log(1-1/alpha). The coefficient is a sufficient proof-budget constant, not asserted optimal. Using t=2 and alpha=4 instead gives the simpler coefficient 8. Both are smaller than 8 sqrt(2), and the large-M coefficient remains on the target scale. Substituting these estimates in section 5 proves the theorem.

## 7. Exact finite checks (not the proof)

Executed locally with Python 3. The first loop checks the complementary-divisor lemma against exact pair enumeration, including composite q (stronger than needed). The second checks the inherited two-block polynomial inequality.

```python
from math import isqrt, comb
from fractions import Fraction

checks=0
for X in range(41):
    for H in range(1,41):
        Y=X+H
        for U in range(1,13):
            pairs=sum(1 for q in range(U+1,isqrt(Y)+1)
                      for j in range(X//(q*q)+1,Y//(q*q)+1))
            assert pairs <= Fraction(2*H,U)+Fraction(Y,U*U)
            checks+=1
print("tail count checks:",checks)

checks=0
for m1,m2 in [(1,1),(3,5),(21,25),(31,35)]:
    def weights(j,m):
        lo=sum((-1)**h*comb(j,h) for h in range(min(j,m)+1))
        return lo,lo+comb(j,m+1)
    for a in range(71):
        for b in range(71):
            l1,u1=weights(a,m1); l2,u2=weights(b,m2)
            assert l1<=int(a==0)<=u1 and l2<=int(b==0)<=u2
            assert l1*u2+u1*l2-u1*u2<=int(a==b==0)<=u1*u2
            checks+=1
print("block pointwise checks:",checks)
```

Output:

    tail count checks: 19680
    block pointwise checks: 20164

## 8. Scope and next weakness

The complementary-divisor lemma exploits actual arithmetic of the integer translates, not arbitrary marginal models. But the remaining rounding budget still counts high-order residue tuples absolutely. This approach does not exploit correlations between different seed elements and supplies no proof that the true discrepancy is exp(O(sqrt(k)/log k)). It improves the additive coefficient, not the order. The large-M regime where the additive term can be absorbed into a fixed sublinear power is correspondingly enlarged. For example, theta=3/4 works if M>=exp(11 sqrt(k)) for sufficiently large k, since (3/4)*11>4 sqrt(e+1); small k can be absorbed in the absolute constant. No claim for the complementary smaller-M regime or simultaneous saturation. No novelty claim; the square-divisor counting switch is elementary and may be classical.
