# Exponential-sum tail bound: exponent 7/30 and a lower-only sieve target

**Status: written analytic argument, self-checked; not Lean-checked or independently refereed.** Research branch only. No solution or priority claim. No computation or numerical witness.

This is a continuation of [TAIL-LOCALIZATION.md](TAIL-LOCALIZATION.md). It improves the seed-height exponent from 1/3 to 7/30 and gives a lower-only formulation at a density-dependent cutoff. It does NOT improve the intrinsic exp(O(sqrt(k))) term. Neither of the two previously proved discrepancy barriers is contradicted.

## 1. Uniform square-divisor tail lemma

For real X>=1, H>=1, Y>=1, put U=X+H. Then

    T(X,H;Y) = #{(m,d) in N^2 : d>Y, X<m d^2<=U}
             << H/Y + U^(7/30),

with an absolute implied constant. The divisor d need not be prime. We count pairs, so repeated representations only increase this upper bound.

Classical inputs: Erdős–Turán discrepancy inequality and the second- and third-derivative van der Corput estimates (see, e.g., [Graham and Kolesnik, *Van der Corput's Method of Exponential Sums*, LMS Lecture Note 126](https://doi.org/10.1017/CBO9780511661976), [third derivative test, Theorem 3.2](https://openmaths.org/courses/NT-ZETA/NT-ZETA-07.html), and [derivative-test survey](https://doi.org/10.1016/j.indag.2015.11.009)). The argument below spells out their use; no prime exponential-sum theorem is needed.

### 1.1. Discrepancy estimates on truncated dyadic blocks

For integers n in any subinterval I of [P,2P], P>=1, let D(f;I) be the unnormalized interval discrepancy of fractional parts {f(n)}: the supremum over arcs J of the absolute difference between the number in J and |J| times the number of n. Endpoint conventions can be handled by limits, with the same bounds up to absolute constants.

For f with |f''| asymptotic in size to lambda throughout I, with a fixed comparability constant, the second derivative estimate and Erdős–Turán give, for any integer K>=1,

    D(f;I) << P/K + P sqrt(lambda K) + lambda^(-1/2).

Indeed the exponential sum at frequency h is O(P sqrt(h lambda)+(h lambda)^(-1/2)), and the Erdős–Turán weights are 1/h. For 0<lambda<=1 choose K=max(1,floor(lambda^(-1/3))). Then

    D(f;I) << P lambda^(1/3) + lambda^(-1/2).

Similarly if |f'''| is comparable to lambda, the third derivative estimate is O(P (h lambda)^(1/6)+P^(1/2)(h lambda)^(-1/6)). Summing the Erdős–Turán weights and choosing K=max(1,floor(lambda^(-1/7))) yields for 0<lambda<=1

    D(f;I) << P lambda^(1/7) + P^(1/2) lambda^(-1/6).

The same bounds hold if the derivative scale is comparable to, rather than exactly equal to, the indicated lambda. Also

    |sum_(n in I) ({f(n)}-1/2)| <= D(f;I),

by integration of the counting distribution function on [0,1]. Thus a difference of floor functions can be summed by its continuous difference plus the two discrepancy errors, without a separate +1 cost for every integer in the block.

### 1.2. Long windows and small divisors

If H>=X then U<=2H and

    T <= U sum_(integer d>Y) d^(-2) << H/Y.

Otherwise H<X and X,U are comparable. We may assume U sufficiently large; small U is absorbed into absolute constants.

For Y<d<=U^(1/5), direct counting gives

    sum (floor(U/d^2)-floor(X/d^2)) << H/Y + U^(1/5).

An empty range contributes zero.

### 1.3. Middle divisors: third derivative, then second derivative

For d in (max(Y,U^(1/5)), U^(3/10)], partition into doubling blocks, truncating at the upper endpoint. On a block d~P, use f_t(d)=t/d^2 for t=X,U. Here |f_t'''| is comparable to lambda=U/P^5<=1. The third derivative discrepancy estimate gives

    D(f_t;I) << U^(1/7) P^(2/7) + U^(-1/6) P^(4/3).

Summing floor(U/d^2)-floor(X/d^2) on the block therefore gives H sum_(d in I) d^(-2) plus an error bounded by the displayed expression. Both error terms increase geometrically with P, so their dyadic sum is O(U^(8/35)+U^(7/30))=O(U^(7/30)). If Y lies above this range it is simply empty.

For d in (max(Y,U^(3/10)), U^(1/3)], use the second derivative of f_t, comparable to lambda=U/P^4<=1. Now

    D(f_t;I) << U^(1/3) P^(-1/3) + U^(-1/2) P^2.

The first term decreases geometrically across doubling blocks and the second increases geometrically. Their summed contributions are O(U^(7/30)+U^(1/6))=O(U^(7/30)). The sum of the continuous main terms over all d>Y in these ranges is O(H/Y).

### 1.4. Large divisors: switch to the complementary factor

Put Z=max(Y,U^(1/3)). For d>Z, necessarily m<=U/Z^2<=U^(1/3). Drop the constraint d>Z after restricting m to this range; this only increases the count. We are left with the sum over these m of

    floor(sqrt(U/m))-floor(sqrt(X/m)).

The continuous main term is

    sum_(m<=U/Z^2) H/[sqrt(m)(sqrt(U)+sqrt(X))] << H/Z <= H/Y.

For m<=U^(1/5) direct rounding adds O(U^(1/5)). For the remainder, use doubling blocks m~P with P>=U^(1/5) and P<=U^(1/3). The phase g_t(m)=sqrt(t/m) has second derivative comparable to lambda=U^(1/2)/P^(5/2)<=1. Consequently

    D(g_t;I) << U^(1/6) P^(1/6) + U^(-1/4) P^(5/4).

Both terms increase geometrically. Their sum over these blocks is O(U^(2/9)+U^(1/6)), which is smaller than U^(7/30). This includes truncated last blocks and the case U/Z^2<1 (empty sum).

Adding all ranges proves the lemma, without a logarithmic factor. QED.

## 2. Application with the existing localized finite sieve

Let A be a nonempty positive k-element squarefree-sum seed including diagonals, M=max A, X>=M an integer, H>=1 an integer, F=k+1, w=4F. Work modulo q=4 in the common seed class. Let mu=prod_(odd p<=w)(1-f_p/p^2) be the exact odd-prime finite-sieve density, where f_p=|{0} union (-A mod p^2)|. Set D=4/mu. As in TAIL-LOCALIZATION.md, suppose the finite sieve gives

    S(X,H) >= (7/8)H/D - E,
    S_(ell,c)(X,H) <= (9/8)H/(D ell^2) + E

for all forbidden c at primes w<ell<=Y. We may take Y=ceil(C0 F D) with a sufficiently large absolute C0, rather than the earlier 16F/mu; the scale is unchanged.

The loss for w<ell<=Y is at most (9/32)H/D+FY E, as before.

For primes ell>Y, apply the lattice-point lemma to each shifted interval (X+a,X+a+H] for a in A union {0}. The diagonal is covered by a=0, since ell is odd. As a<=M<=X, X+a+H<=2(X+H). The total large-prime loss is bounded by

    C1 F (H/Y + (X+H)^(7/30))

for an absolute C1 (absorbing the factor 2^(7/30)). Choose C0>=16 C1 and >=1. Then the first term is <=H/(16D). No conditioning is used above Y, and no further split or summation of per-prime rounding errors is required.

Subtracting losses from the lower count yields

    N_legal >= (17/32)H/D - (1+FY)E - C1 F (X+H)^eta,

where eta=7/30.

Using (X+H)^eta<=X^eta+H^eta, choose H=ceil(C2[D E(1+FY)+F D X^eta+(F D)^(1/(1-eta))]), with a sufficiently large absolute C2. Each of the three subtractive errors is <=H/(16D), and hence N_legal >= (11/32)H/D>H/(4D). This is an explicit big-O transfer in terms of F,D,E with absolute constants.

As proved in TAIL-LOCALIZATION.md, including all odd primes up to w in ordinary Bonferroni gives the assumed inequalities with E=R=exp(O(sqrt(k))) and mu^(-1)=exp(O(rho)), rho=sqrt(k)/log(k+2). The conditional error remains exactly R after imposing a class at any ell>w, regardless of the size of ell. Since Y=O(FD)=exp(O(rho)), this gives the unconditional every-seed bound

    L(A)-M <= exp(C sqrt(k)) + exp(C rho) M^(7/30).

More generally the same window estimate holds for X>=M. The coefficient on the height term stays on the target scale, and the original Bonferroni error enters only linearly. This improves the exponent 1/3 in the previous research note; it does not improve the order of its intrinsic term.

## 3. Lower-only sufficient condition, no conditional upper estimate

One can eliminate conditional counting as an *input* altogether, at the price of extending the finite sieve to an explicitly bounded cutoff. Let Y=ceil(C0 F D) as above, and let nu be the product density (odd primes only) through Y. Since g_p<=F/p^2 and w=4F, the elementary product inequality gives

    nu >= mu (1-F sum_(n>w) n^(-2)) >= (3/4)mu,
    nu <= mu.

Suppose that, for every genuine seed and integer window X>=M,H>=1, the count S_Y in the common mod-4 class passing all primes <=Y obeys just

    S_Y(X,H) >= c H nu/4 - E(k)

for a fixed absolute c>0 and E(k)<=exp(O(rho)). Choose C0 large enough in terms of c and C1 so that the tail main term C1 F H/Y <= c H nu/8 (using nu>=3mu/4 and D=4/mu). The same square-divisor lemma bounds all residual losses by that main term plus C1 F (X+H)^eta. Choosing H of order

    D E(k) + FD X^eta + (FD)^(1/(1-eta)) + 1

with a sufficiently large constant depending on c gives a legal extension and proves the target with theta=7/30. No upper estimates on individual forbidden classes appear anywhere in this reduction.

The new cutoff Y is at most exp(O(rho)) and the added prime tests change the product density by at most a fixed factor. However, this is a DIFFERENT finite-sieve problem, not an assertion that the lower bound through w automatically persists through Y. Applying ordinary absolute-error Bonferroni directly through Y can worsen its budget; the previously proved block-dual obstruction is still present. No exponent improvement is hidden in this reformulation, and the lower estimate remains conjectural.

## 4. Scope and next target

* Proved: uniform square-divisor tail bound H/Y+U^(7/30), the improved every-seed bound, and the lower-only sufficient condition.
* Not proved: the target exp(O(rho)) intrinsic term, relative-discrepancy positivity at the larger cutoff, or the stronger simultaneous saturation extension.
* The exponent 7/30 is an elementary consequence of classical exponential-sum tools, not a claim of optimality or novelty in the squarefree-gap literature. Konyagin's quadratic-modulus Brun sieve is background only; the Math-Net PDF screenshot was unavailable and no argument here depends on inspecting it.
* For fixed theta>7/30, the new unconditional estimate implies the desired form on sufficiently high seeds M>=exp(C_theta sqrt(k)), but not uniformly at lower heights. The intrinsic loss is still the bottleneck; further marginal improvements to eta will not resolve it.
* Next attack: positivity of the actual interval sieve through the density-dependent cutoff, using arithmetic dependence among the CRT remainders rather than independent absolute errors. The transfer now needs only this lower bound if the larger cutoff is used.

No computational evidence, finite witness, upstream PR, Lean changes, or solution claim.
