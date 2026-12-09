# Multiscale lower sieve with absorbed near tail

**Status: written proof, self-checked; not Lean-checked or externally reviewed.** Ordinary legal-extension sieve, no solution/priority claim or upstream PR. Follow-up to EXACT-SMALL-PRIME-EXPANSION.md and DENSITY-ADAPTIVE-TAIL-TRANSFER.md. All analytic inputs are elementary CRT/Bonferroni, the prime number theorem and the pinned finite-profile realization lemma (the latter only for the barrier in §6).

## 1. Result

For a genuine nonempty positive size-k squarefree-sum seed A, let M=max A, K=k+1, z=ceil(sqrt(2K)), w=4K, s=z/log z. At every odd prime let F_p={0} union (-A mod p^2), f_p=|F_p|, g_p=f_p/p^2. Then uniformly over seeds and integer starts X>=M there exists a legal next term within a window of length

    H <= exp((C_*+o(1)) z) + exp(O(s))(1+X^(1/3)),

where the explicit constant (not an optimized lower limit) is

    a=9/8, u=9/2,
    I(a,u)=int_a^infinity log((1+u/(2t^2))/(1-1/(2t^2))) dt,
    C_*=2a+2 I(a,u)/log u = 5.0585941005... .

This improves the earlier additive coefficient 6.679101... to 5.058594..., a reduction of about 24.3%. The coefficient of X^(1/3) remains exp(O(s)); the target exp(O(s))(1+X^theta) for all seeds is still open. Unlike the previous transfer, the proof constructs a single pointwise lower weight for *all* primes through a density-adaptive cutoff Y=exp(O(s)). It does not require a separate upper estimate in each near-tail prime-square class. Mixed CRT moments still occur and retain their usual rounding costs; we do not claim to avoid them.

## 2. Split the primes by their different costs

Take k sufficiently large so az<v<w, with v=ceil(z(log z)^2). Bounded k can be covered by the earlier theorem with adjusted absolute constants. Split the odd primes into disjoint sets

    P0: p<=az
    P1: az<p<=v
    P2: v<p<=w
    P3: w<p<=Y.

Write Delta=prod_{3<=p<=w}(1-g_p), Y=ceil(32K/Delta), D=4/Delta. All products/sums are over primes. The seed forces its common mod-4 class b. At odd primes g_p<=(p^2+1)/(2p^2)<=5/9, and for p>z, g_p<1/2. The standard Chebyshev estimates therefore give Delta^(-1)=exp(O(s)); in particular K,D,Y=exp(O(s)). Also lambda_3=sum_{p in P3}g_p<=K sum_{n>w} n^(-2)<=1/4.

For i=1,2 let Pi_i=prod_{p in Pi}(1-g_p), lambda_i=sum_{p in Pi}g_p, Phi_i=sum_{p in Pi}f_p (the subscripted Pi_i denotes the product, not the prime set Pi). Let m_1 be the least positive odd integer with

    u^(m_1+1) >= 16 prod_{p in P1}(1+u g_p)/Pi_1.

Let m_2 be the least positive odd integer >=e^2 lambda_2+4. Both choices give e_(m_i+1)(g)<=Pi_i/16, by the generating-product bound and the original factorial bound respectively. In the second case use e_j<=e^(-j) for j>=e^2 lambda_2 and Pi_2>=e^(-2 lambda_2). Define

    B=prod_{p in P0} min(1+f_p,p^2-f_p),
    R_i=sum_{j=0}^{m_i+1} Phi_i^j/j!,
    Phi_3=sum_{p in P3}f_p,
    E=B R_1 R_2 (3+Phi_3).

## 3. One lower weight for the entire expanded sieve

Let h_p(x) be the hit indicator of F_p and I_i=prod_{p in Pi}(1-h_p(x)). Let L_i,U_i be the odd m_i and even m_i+1 Bonferroni polynomials in the hits for i=1,2. Pointwise L_i<=I_i<=U_i and U_i>=0. Put H_3=sum_{p in P3}h_p and

    V=I_0 [L_1 U_2 + U_1 L_2 - U_1 U_2 (1+H_3)].

Then V<=I_0 I_1 I_2 I_3 pointwise. If H_3>=1, the bracket equals U_1 U_2(1-H_3)-(U_1-L_1)U_2-U_1(U_2-L_2)<=0. If H_3=0, use (U_1-I_1)(U_2-I_2)>=0 and L_i<=I_i to get the bound. This argument permits negative L_i and requires no pointwise positivity of V.

Take exact uniform CRT means over all odd primes through Y. By block independence, U_i has mean between Pi_i and (17/16)Pi_i, and U_i-L_i has mean at most Pi_i/16. Consequently

    mean V >= Delta [1-lambda_3-2(17/256)] >= Delta/2.

For the rounding budget, expand I_0 using the cheaper of the allowed-class sum and 1 minus forbidden-class sum at every p. Its coefficient l1 norm is at most B. The l1 norm for each L_i,U_i after expanding the hit sets into their residue classes is at most R_i. The norm of H_3 is Phi_3. Thus V is a sum of signed CRT class indicators with total coefficient l1 norm <=E. Every term has at most one class per prime and the disjoint block products preserve coprimality.

In any integer window (X,X+H], restrict to x=b mod 4. Summing V and using at most one rounding error per expanded CRT class gives

    S_Y >= H Delta/8 - E = H/(2D)-E,

where S_Y counts x passing every prime through Y. This is a single unconditioned lower count. If we further impose any residue c mod q^2 at a prime q>Y, the same pointwise lower weight has sum at least H Delta/(8q^2)-E in that class: every CRT modulus is multiplied by q^2 and the coefficient budget E is unchanged. More precisely the signed sum differs from (H/(4q^2)) mean V by at most E. This is not an upper count after conditioning, and makes no claim for q already in the sieve.

## 4. Remaining tail, no conditioned estimate needed

Let T=ceil(max(128K/Delta,(X+H)^(1/3))). For Y<q<=T, raw CRT counting within b mod 4 gives a total loss at most

    K H/(4Y)+KT <= H/(32D)+KT.

For q>T discard mod 4. Each violation is q^2 dividing one of K forms x+c with c in {0} union A, and 0<=c<=X. The divisor-switch argument from DENSITY-ADAPTIVE-TAIL-TRANSFER.md with W=1 gives at most 2H/T+(X+H+c)/T^2 pairs per form. Thus the far loss is at most

    2KH/T+2K(X+H)/T^2 <= H/(16D)+2K(X+H)^(1/3).

Using T<=128K/Delta+(X+H)^(1/3)+1, subtraction yields a legal count >=

    H/(4D) - A0 - 3K(X+H)^(1/3),
    A0=E+128K^2/Delta+K.

For example take integer H=ceil(16D A0+48DK X^(1/3)+(48DK)^(3/2)). The three error terms after splitting (X+H)^(1/3)<=X^(1/3)+H^(1/3) are each <=H/(16D), leaving a positive count. Therefore a bound on E transfers directly to H<=exp(O(s))(E+1+X^(1/3)).

This also proves a more general reduction: any uniform lower count S_Y>=c H Delta/4-E with fixed c>0, Y>=const(c)K/Delta, and E=exp(O(s)), gives the target gap with theta=1/3 (adjust the raw-tail cutoffs to c). No per-class upper estimate is required if the near tail has already been absorbed. Such a strong lower count has not been established. The present E is much larger.

## 5. Account for every exponent

The prime number theorem and partial summation give lambda_2=O(K/(v log v))=O(s/(log z)^2), so m_2=O(1+s/(log z)^2). Since Phi_2<=K w=O(z^4), log R_2=o(z). Also Phi_3<=K Y=exp(O(s)), so log(3+Phi_3)=O(s)=o(z). This explains why the large-prime block can be absorbed cheaply, despite its exponential cutoff.

For P1, put F(t)=log((1+u/(2t^2))/(1-1/(2t^2))). As g_p<=K/p^2<=z^2/(2p^2),

    log[prod_{p in P1}(1+u g_p)/Pi_1]
       <= sum_{p>az} F(p/z)
       = (I(a,u)+o(1))s.

The last step follows by PNT on each compact interval and Chebyshev tail control since F(t)=O(t^-2). Thus m_1<=(I(a,u)/log u+o(1))s. Crucially Phi_1<=K pi(v)=O(z^3 log z), rather than O(z^4/log z). Bounding the sum defining R_1 by its deterministic maximal truncation and applying Stirling gives

    log R_1 <= (2 I(a,u)/log u + o(1)) z.

Indeed log(Phi_bar/m_bar)=(2+o(1))log z for Phi_bar=C z^3 log z and m_bar=ceil((I/log u+epsilon)s)+2; let epsilon decrease to zero after the asymptotic estimate. The exact small-prime norm satisfies log B<=2 sum_{p<=az}log p=(2a+o(1))z. Hence log E<=(C_*+o(1))z.

For checking the numerical constant, integration by parts gives

    I(a,u)=-a log((1+u/(2a^2))/(1-1/(2a^2)))
           +2 sqrt(u/2) atan(sqrt(u/2)/a)
           +sqrt(2) atanh(1/(sqrt(2)a)).

At a=9/8, u=9/2 the values computed in Python are I=2.1121714516602785, I/log u=1.4042970502630696, C_*=5.05859410052614. The exact expression, not floating point, is the theorem's constant. These choices are fixed rational parameters; no global optimality is claimed.

## 6. A trap in replacing this lower count by a maximum-gap bootstrap

**Separate written barrier.** For any integer Y>=64K, put r=pi(Y)-pi(Y/2). There exists a genuine k-element seed A with a window of length 4kr above M containing no candidate in the correct mod-4 class that passes the odd primes through Y. Indeed list the r primes Y/2<p<=Y, assign to each k consecutive members of the list 1,5,...,4kr-3, and prescribe its seed image as the negatives of those k assigned integers mod p^2. All assigned integers are positive and <p^2/2: 4kr<=4kY<Y^2/8<p^2/2 when Y>=64K. The images therefore contain no zero and no opposite pair. Prescribe singleton {1} at every other odd prime through Y and common mod-4 class 1. The finite-profile realization lemma in REFEREE-GAP.md §2 produces a genuine seed. The entire interval (0,4kr] is rejected (wrong mod-4 class or assigned prime); shift it by a multiple of 4 prod_{3<=p<=Y}p^2 to put it above M without changing the sieve pattern.

It follows that the worst-case expanded-sieve maximal gap G_Y is at least 4kr=Omega(kY/log Y) for large Y by PNT. In particular a *uniform* bootstrap using only G_Y, counting at least H/G_Y core survivors and choosing Y>=c K G_Y to make the raw tail smaller, cannot close for fixed c>0 on all seeds when Y=exp(O(s)) and Y>=64K: the necessary inequality would imply log Y=Omega(kK), whereas log Y=O(s). Even the actual gap of the constructed seed violates that self-consistency at the prescribed Y. This is not a statement about an adaptive choice of Y for one fixed seed across all cutoffs, nor a bound on the phase or size M of these seeds, and does not disprove the target next-term gap. It is a caution that the unconditioned reduction in §4 needs a density-proportional lower count at sufficiently long windows, not a circular cutoff chosen from a uniform maximum-gap estimate.

## 7. Executed replay

Exact finite arithmetic checks for §3 using a genuine seed, artificial disjoint blocks to exercise the algebra, and m_1=m_2=1 (not required to satisfy the asymptotic parameter choices in this sanity check). This tests the pointwise inequality and the exact signed-sum rounding bound, including conditioning. It is not a numerical proof of the asymptotic theorem, nor a finite seed witness for §6.

```python
from fractions import Fraction as F
from math import comb,prod,isqrt
from itertools import combinations
A=[1,5,21,37,41,65,73,101]
assert all(all((a+b)%(p*p) for p in range(2,isqrt(a+b)+1))
           for a in A for b in A)
P0=[3,5]; P1=[7,11]; P2=[13,17,19,23,29,31]; P3=[37,41,43]
m1=m2=1; P=P0+P1+P2+P3
bad={p:{0}|{(-a)%(p*p) for a in A} for p in P}
g={p:F(len(bad[p]),p*p) for p in P}
B=prod(min(1+len(bad[p]),p*p-len(bad[p])) for p in P0)
def binpoly(h,m):
    return sum((-1)**j*comb(h,j) for j in range(min(h,m)+1))
def mean(P,m):
    e=[F(1)]+[F(0)]*m
    for p in P:
        for j in range(m,0,-1): e[j]+=e[j-1]*g[p]
    return sum((-1)**j*e[j] for j in range(m+1))
def weight(x):
    h1,h2,h3=(sum(x%(p*p) in bad[p] for p in Q) for Q in (P1,P2,P3))
    l1,u1=binpoly(h1,m1),binpoly(h1,m1+1)
    l2,u2=binpoly(h2,m2),binpoly(h2,m2+1)
    return (l1*u2+u1*l2-u1*u2*(1+h3))*int(
        all(x%(p*p) not in bad[p] for p in P0))
l1,u1=mean(P1,m1),mean(P1,m1+1)
l2,u2=mean(P2,m2),mean(P2,m2+1)
mu=prod(1-g[p] for p in P0)*(l1*u2+u1*l2-u1*u2*(1+sum(g[p] for p in P3)))
R=lambda Q,m:sum(prod(len(bad[p]) for p in J)
                 for j in range(m+2) for J in combinations(Q,j))
E=B*R(P1,m1)*R(P2,m2)*(3+sum(len(bad[p]) for p in P3))
checked=0; pointwise=0
for X,H in [(101,1000),(500,3000),(12345,9000)]:
    for x in range(X+1,X+H+1):
        assert weight(x)<=int(all(x%(p*p) not in bad[p] for p in P))
        pointwise+=1
    for q,c in [(None,0),(47,0),(47,1),(53,(-101)%(53*53))]:
        total=sum(weight(x) for x in range(X+1,X+H+1)
                  if x%4==1 and (q is None or x%(q*q)==c))
        main=F(H,4*(1 if q is None else q*q))*mu
        assert abs(total-main)<=E
        checked+=1
print('pointwise:',pointwise,'window bounds:',checked,
      'B:',B,'exact l1 budget:',E)
```

Actual output: `pointwise: 13000 window bounds: 12 B: 36 exact l1 budget: 137160000`.

## 8. Remaining gap

The expensive dense block still costs exp(Theta(z)) in the available absolute rounding budget. This pass improves its leading sufficient-bound constant and avoids a separately conditioned near-tail upper sieve, but does not resolve log M=o(z), does not prove the required exponent in k, and does not bound M in the adversarial profiles. No priority claim, Lean edits or upstream PR.
