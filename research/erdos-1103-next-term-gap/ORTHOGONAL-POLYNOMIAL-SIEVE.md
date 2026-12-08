# Orthogonal-polynomial replacement for Bonferroni

**Status:** written proof, self-checked; exact finite-model replay run separately. Not Lean-checked, independently refereed, or a solution/priority claim. Ordinary legal extensions only. Continues [BALANCED-HEAD-DIVISOR-TAIL.md](BALANCED-HEAD-DIVISOR-TAIL.md), [TWO-BLOCK-DENSITY-TAIL.md](TWO-BLOCK-DENSITY-TAIL.md), and [MODULUS-CUTOFF-BARRIER.md](MODULUS-CUTOFF-BARRIER.md). No upstream PR, no changes to Dot's work. The classical orthogonal-product/reproducing-kernel and squared-weight ideas are related to Selberg sieving; no novelty claim about the general method.

## 1. Result

For every nonempty positive integer seed A of size k with all pair sums, diagonals included, squarefree, M=max A, and integer X>=M, some legal extension lies in (X,X+H] with

    H <= exp((4 sqrt(2)+o(1)) sqrt(k))
         + exp(O(sqrt(k)/log(k+2))) (1+X^(1/3)).

The constants and o(1) are uniform in A and X. This reduces the previous sufficient additive coefficient 4 sqrt(e+1) to 4 sqrt(2), without worsening the density-scale coefficient of X^(1/3). It uses only one fixed mod-4 class, no exact head enumeration. This does not change the sqrt(k) order of the remaining worst-case upper budget.

## 2. Product-space sieve lemma (exact)

Let n>=0, g_i in (0,1), and let X_i be independent Bernoulli(g_i) variables (1 means forbidden). Set J=sum X_i, lambda=sum g_i and Pi=product(1-g_i). Let 0<=d<=n be an integer, and define

    Y_i=(g_i-X_i)/(1-g_i),
    T_d=sum_{S subset [n], |S|<=d} product_{i in S} g_i/(1-g_i),
    P_d=(1/T_d) sum_{S subset [n], |S|<=d} product_{i in S} Y_i,
    U=P_d^2, L=(1-J)P_d^2.

Here products over empty sets are 1. Pointwise on {0,1}^n,

    L <= 1_{J=0} <= U,  U>=0.

Indeed at zero all three equal one, and elsewhere L<=0<=U. Crucially, this lower bound does not require any sign control on P_d itself.

The Y_i are centered and have second moment g_i/(1-g_i). Their squarefree products are pairwise orthogonal under the independent law. Consequently

    E U = 1/T_d = Pi/(1-tau), where tau=Pr(J>d).

The second equality follows because Pi times each product of odds is the probability of the corresponding exact set of ones. Since U=1 at zero and J<=n,

    0 <= E(U-L)=E(J U) <= n(E U-Pi)=n Pi tau/(1-tau).

Thus if tau<=1/(1000(n+1)), then E U<=1.002 Pi, E(U-L)<=0.002 Pi, and E L>=0.998 Pi. These conservative constants also cover the empty block. All polynomial assertions are on the Boolean cube, i.e. powers X_i^2 reduce to X_i.

A sufficient degree is

    B=log(1000(n+1)),
    d=min(n,ceil(lambda+2 sqrt(lambda B)+2B)).

Proof of the tail estimate: if d=n there is no tail. Otherwise lambda>0 (empty block handled already). For 0<u<=1, independence and 1+v<=exp(v) give E exp(u(J-lambda)) <= exp(lambda(e^u-1-u)) <= exp(lambda u^2), since e^u-1-u<=u^2 on [0,1] (e.g. its power series). Set u=min(1,sqrt(B/lambda)), s=2 sqrt(lambda B)+2B. If lambda>=B then us>=2B and lambda u^2=B; otherwise us>=2B and lambda u^2<=B. Markov's inequality gives Pr(J>d)<=exp(-B). QED.

The degree of U is at most 2d and that of L at most 2d+1. Thus the asymptotic degree requirement is 2 lambda+o(sqrt(k)/log k) in the application, replacing the earlier sufficient Bonferroni multiplier 4 or e+1. No assertion of optimality.

## 3. Explicit absolute CRT rounding norm

For a block of odd primes p with f_p forbidden residue classes and g_p=f_p/p^2, assume 1<=f_p and g_p<=5/9. For a multilinear polynomial C=sum_S c_S product_{p in S} X_p, define

    ||C||_f = sum_S |c_S| product_{p in S} f_p.

The Boolean relation X_p^2=X_p makes this norm submultiplicative: f_{S union T}<=f_S f_T because every f_p>=1. Triangle inequality handles coincident monomials.

Write Phi=sum f_p. For Y_p as in section 2,

    ||Y_p||_f=(g_p+f_p)/(1-g_p) <= 4 f_p.

Since T_d>=1 and e_j(f)<=Phi^j/j!,

    ||P_d||_f <= A_d := sum_{j=0}^d (4 Phi)^j/j!,
    ||U||_f <= A_d^2,
    ||L||_f <= (1+Phi) A_d^2.

This is a bound on the actual coefficient norm, not just polynomial degree. In particular squaring the polynomial has been fully charged in the rounding budget.

## 4. Two blocks and conditioning

For ordinary legal extensions retain the seed's common odd class b mod 4. Write K=k+1, w=4K, y=min(w,sqrt(K) log^2(K+2)). At odd primes F_p={0} union (-A mod p^2), f_p=|F_p|, g_p=f_p/p^2. The opposite-pair condition gives

    f_p<=min(K,(p^2+1)/2), g_p<=5/9.

Partition odd primes <=w into P_1={p<=y} and P_2={y<p<=w}. For each block use section 2 with its own n_i,lambda_i,d_i,Pi_i and section 3 with its own Phi_i,A_i. Let Pi=Pi_1 Pi_2 and form

    U=U_1 U_2,
    L=L_1 U_2+U_1 L_2-U_1 U_2,
    R=(3+Phi_1+Phi_2) A_1^2 A_2^2.

The pointwise sandwich L<=I_1 I_2<=U holds as in the prior two-block note: U_1 U_2-I_1 I_2 <= (U_1-L_1)U_2+U_1(U_2-L_2). Expectations under the independent reference law satisfy

    E U <= 1.002^2 Pi < 1.03 Pi,
    E L >= [1-2(0.002)(1.002)]Pi > 0.97 Pi.

Both coefficient norms are at most R by section 3 and submultiplicativity. No exact small-prime head or CRT class beyond mod 4 is fixed.

For I=(X,X+H], let D=4, or D=4q^2 when additionally imposing x=c mod q^2 for any prime q>w and any c. The interval count of each monomial differs from H/D times its product-law expectation by at most product f_p, one rounding per CRT tuple. The coefficient norm thus gives the exact error bound R in either setting. Writing S for the count passing all odd primes <=w and S(q,c) for its conditioned version (both within mod-4 class b),

    S >= 0.97 H Pi/4 - R,
    S(q,c) <= 1.03 H Pi/(4q^2) + R.

Both estimates hold in either setting with denominator D; no hidden q factor. The low-modulus barrier does not apply because the polynomials can use high-order moduli, whose costs are explicitly counted by R.

## 5. Uniform asymptotics

Let z=sqrt(2K). Prime number theorem and partial summation give

    lambda_1+lambda_2 <= 0.5 pi(z) + O(1) + K sum_{p>z} p^(-2)
                       <= (2 sqrt(2)+o(1)) sqrt(k)/log k.

The density bound -log(1-g)<=1.5g for g<=5/9 yields log(1/Pi)=O(sqrt(k)/log(k+2)). For large k, y=sqrt(K) log^2(K+2), and

    lambda_2 <= K sum_{p>y} p^(-2)=o(sqrt(k)/log k),
    Phi_1<=K y=k^(3/2+o(1)), Phi_2<=K w=O(k^2),
    B_i=O(log(k+2)).

Since sqrt(lambda_i B_i)+B_i=o(sqrt(k)/log k) uniformly, the sufficient degree satisfies

    d_1<=(2 sqrt(2)+o(1)) sqrt(k)/log k,
    d_2=o(sqrt(k)/log k).

Bound A_1 by the exponential sum with deterministic upper caps N=(2 sqrt(2)+o(1))sqrt(k)/log k (rounded up) for d_1, and 4Ky for 4Phi_1. The terms increase up to N for large k. Thus by N!>=(N/e)^N,

    log A_1 <= log(N+1)+N log(4eKy/N)
             <= (2 sqrt(2)+o(1)) sqrt(k).

For A_2 the crude log bound log(d_2+1)+d_2 log(max(1,4Phi_2))=o(sqrt(k)) suffices. Hence the actual charged rounding norm has upper budget

    log R <= (4 sqrt(2)+o(1)) sqrt(k).

All estimates hold uniformly even when actual lambda_i is small; the deterministic caps avoid assuming a lower bound on d_i. For bounded k all parameters are finite and bounded uniformly.

## 6. Tail and positivity (reuse complementary-divisor result)

The estimates in section 4 exactly satisfy the hypotheses of section 5 of [BALANCED-HEAD-DIVISOR-TAIL.md](BALANCED-HEAD-DIVISOR-TAIL.md). For completeness choose V=ceil(96K/Pi). The intermediate tail w<q<=V contributes at most 1.03 H Pi/16 + K V R by the conditioned upper bound. For q>V use the complementary-square-divisor count for each positive translate x+a, a in A union {0}, giving at most H Pi/32 + 2K [2(X+H)]^(1/3). Therefore the count of legal extensions exceeds

    H Pi/8 - (1+KV)R - 2*2^(1/3)K (X^(1/3)+H^(1/3)).

It is greater than H Pi/16 if H is at least the ceiling of

    48(1+KV)R/Pi
    + (96*2^(1/3)K/Pi)^(3/2)
    + 96*2^(1/3)K X^(1/3)/Pi.

As log V=O(sqrt(k)/log(k+2)), section 5 proves section 1. In particular theta=3/4 in the requested target is now sufficient when M>=exp(8 sqrt(k)): the additive term is absorbed by M^(3/4) since 6>4 sqrt(2). The absolute constant may absorb bounded k.

## 7. Exact finite replay (actually run)

Python 3 standard library; enumerates every pattern for several heterogeneous/homogeneous probabilities, including an insufficient truncation degree (the pointwise bounds still hold, but the lower mean can be negative), and the empty block. Tests the exact normalization identity, the weighted error bound and the conditional small-tail implication. Numerical values printed below are for display only.

```python
from fractions import Fraction as F
from itertools import product

def elem(vals,d):
    v=[F(1)]+[F(0)]*d
    for x in vals:
        for j in range(d,0,-1): v[j]+=x*v[j-1]
    return sum(v)

profiles=[([F(1,20)]*8,4),
          ([F(1,9),F(2,9),F(1,25),F(3,25),F(1,49),F(4,49)],4),
          ([F(5,9),F(13,25),F(25,49)],3),
          ([F(1,2)]*6,2),([],0)]
checks=0
for g,d in profiles:
    n=len(g); pi=F(1)
    for p in g: pi*=1-p
    T=elem([p/(1-p) for p in g],d)
    eu=el=tail=ej=F(0)
    for x in product([0,1],repeat=n):
        mass=F(1)
        for a,p in zip(x,g): mass*=p if a else 1-p
        J=sum(x)
        P=elem([(p-a)/(1-p) for p,a in zip(g,x)],d)/T
        U=P*P; L=(1-J)*U; I=int(J==0)
        assert L<=I<=U
        eu+=mass*U; el+=mass*L; ej+=mass*J*U
        if J>d: tail+=mass
        checks+=1
    assert eu==1/T==pi/(1-tail)
    assert ej<=n*(eu-pi) and el==eu-ej
    if tail<=F(1,100*(n+1)):
        assert el>=F(99,100)*pi and eu<=F(102,100)*pi
    print(n,d,'tail=',float(tail),'lower/Pi=',float(el/pi),'upper/Pi=',float(eu/pi))
print('exact patterns checked:',checks)
```

Output:

    8 4 tail= 1.54048828125e-05 lower/Pi= 0.9999441336274105 upper/Pi= 1.0000154051201267
    6 4 tail= 2.035365922635116e-05 lower/Pi= 0.9999305027137642 upper/Pi= 1.0000203540735062
    3 3 tail= 0.0 lower/Pi= 1.0 upper/Pi= 1.0
    6 2 tail= 0.65625 lower/Pi= -1.0578512396694215 upper/Pi= 2.909090909090909
    0 0 tail= 0.0 lower/Pi= 1.0 upper/Pi= 1.0
    exact patterns checked: 393

This checks probability models, not actual seeds or integer intervals. The norm, tail and asymptotic bounds above are written proofs rather than empirical extrapolations.

## 8. What is and is not unlocked

The previous factor 4 multiplying first-moment pressure was proof-dependent. Orthogonality reduces it to 2 in the degree and charges every coefficient in the rounding norm. This construction is reusable for other independent local-product sieves with CRT counting errors. But neither the fixed-modulus obstruction nor the absolute rounding problem has disappeared: the modulus-budget barrier rules out a direct target-scale cutoff for arbitrary pointwise lower weights. To reach the unrestricted target, interval-specific control of signed high-order errors (or structural constraints on seeds at smaller M) is still needed. The coefficient 4 sqrt(2) is a sufficient upper bound, not an intrinsic growth constant or a lower bound. No claim that simultaneous saturation obeys this theorem.
