# Finite versus infinite probabilistic square weight

Status: complete proof draft / needs independent review and novelty audit. AI-assisted research for Sven Hardy Benson. Not a proof of the discrete square-weight conjecture. The qualitative result below replaces the earlier family-by-family Lie-type estimates. No sharp numerical upper bound is claimed.

## Main statements

Let P be a free product of finitely many odd-prime cyclic groups, G its profinite completion, psi the factorwise inversion automorphism, and delta(h)=h^-1 psi(h). For k independent Haar-uniform chords h_j in G define Q_k as the quotient by the closed normal closure of delta(h_j)^2. Define probabilistic square weight as the least k for which Pr(Q_k=1)>0, or infinity.

**Theorem (proof draft).** For any three distinct odd primes p,q,r, the probabilistic square weight of the profinite completion of C_p*C_q*C_r is finite. In contrast, for C_3*C_5*C_3*C_5 it is infinite. The respective deterministic topological square weights are 1 and 2. More generally, for any fixed number of odd-prime cyclic factors, the contribution of all Lie-type finite simple quotients to the orbit-product convergence criterion is summable for some finite k depending only on the number of factors.

The new ingredient is a uniform commuting-conjugate estimate, including outer automorphisms, derived from Larsen--Tiep's 2024 character bound. The proof uses CFSG and standard finite Lie-type estimates.

## 1. Orbit product

Let e_p denote the multiplicity of order-p factors. For every orbit O of psi on kernels of epimorphisms G -> nonabelian finite simple groups, let p_O be the probability that delta(h)^2 maps to 1 in one (hence all) coordinates of O. The equivalence follows from psi(delta(h))=delta(h)^-1.

Any finite collection of distinct simple kernels has surjective joint map to the product: induct using Goursat, since any simple quotient of a product of nonabelian simples is one coordinate. Adding the abelianization preserves surjectivity by Goursat and perfectness of the simple product. Haar pushforward gives independent uniform coordinates. The abelianization is product_p F_p^(e_p), with psi inversion and delta(h)^2=-4h there. Consequently, for k>=max e_p,

    Pr(Q_k=1) = product_p product_(j=0)^(e_p-1) (1-p^(j-k)) * product_O (1-p_O^k).

A nontrivial profinite quotient admits a nontrivial finite simple quotient. Take the limit of the finite collections of tests; the kernels are countable since G is finitely generated. Each p_O<1 because in a nontrivial simple image some distinguished generator survives and its delta-square is its (-4)th power, nontrivial by odd prime order. Positivity is therefore equivalent to convergence of sum_O p_O^k. For paired kernels, the coordinates are interchanged by isomorphisms under psi, so the image of delta(h) in one coordinate is uniform in S. Thus p_O=|{s in S:s^2=1}|/|S|. For fixed kernels, write t for the induced involution in Aut(S) (nonidentity, since otherwise all odd-order generator images would die). Regard S as Inn(S). Then p_O=Pr([t,t^g]=1) for g uniform in S.

## 2. Uniform Lie-type estimate

Let n be the fixed number of cyclic factors and let N=|S|. For a fixed kernel the images a_i generate S, and t inverts them. Hence t and a_i t are S-conjugate (use an appropriate power of a_i, since its order is odd). The n+1 conjugates t,a_1 t,...,a_n t have trivial common centralizer in S: an element centralizing them centralizes all a_i. The intersection-index inequality implies

    N <= |t^S|^(n+1).

Set theta=1/(n+1) and C=t^S, so |C|>=N^theta. This argument also applies to outer involutions.

### Small-class estimate

For any fixed theta>0 there is epsilon in (0,theta/4] such that, outside finitely many Lie-type simple groups, the set B={x in S: |x^S|<N^epsilon} has size at most N^(theta/2).

Indeed for rank r and field size q, standard order formulas give q^(c0 r^2)<=N<=q^(C0 r^2) for absolute positive c0,C0 (allow finite exceptions), and the Fulman--Guralnick class-number bound gives k(S)<=27.2 q^r. For sufficiently large r, k(S)<=N^(theta/4), so |B|<=k(S)N^epsilon<=N^(theta/2). For bounded r<=R, every nontrivial conjugacy class has size at least the minimum nontrivial complex character degree, by the faithful conjugation permutation action; the standard minimum-degree bound is >=q^(r/3) outside finite exceptions. Choose epsilon smaller than 1/(3 C0 R) as well. Then B={1}. The same argument applies with the usual rank/field convention for twisted types. The bounded-rank estimates can alternatively be read directly from the order and smallest-class bounds; see references below.

### Uniform mixing, including outer t

Take independent uniform c_1,c_2 in C, and let mu be the law of c_1 c_2. It is an S-conjugation-invariant probability on S, since t has order two and both c_i belong to the same coset of S in <S,t>. Conditional on c_1, multiplication by c_1 is injective on C, so

    mu(B) <= |B|/|C| <= N^(-theta/2).

For a nontrivial irreducible complex character chi of S with degree d, the central measure acts by the scalar lambda_chi=E_mu[chi(x)]/d (Schur's lemma). Larsen--Tiep, Uniform Character Bounds, Theorem A, supplies an absolute c>0 with

    |chi(x)|/d <= d^(-c log_N |x^S|).

On S\B this is <=d^(-c epsilon), and on B it is <=1. Since d<=N^(1/2),

    |lambda_chi| <= d^(-c epsilon)+N^(-theta/2)
                 <= 2 d^(-eta), eta=min(c epsilon,theta)>0.

Minimum nontrivial character degrees tend to infinity along Lie-type simple groups as N tends to infinity (standard rank/field lower bound). Discarding finitely many groups, this is <=d^(-eta/2). Choose an integer m>=12/eta, independent of S and of t. Fourier inversion for central measures gives, uniformly for x in S,

    |N mu^{*m}(x)-1| <= sum_(chi != 1) d^2 |lambda_chi|^m
                      <= sum_(chi != 1) d^(-4)
                      <= 27.2 q^(-r/3).

For sufficiently large groups this is <=1. Thus mu^{*m}(x)<=2/N. This is the only mixing input, derived from the published bound rather than assuming a bound for outer automorphisms.

### Turning mixing into a survival bound

If all 2m independent samples from C commute with t, their product lies in C_S(t). The probability of this sufficient event is p_O^(2m). The law of their product is mu^{*m}. Hence

    p_O^(2m) <= mu^{*m}(C_S(t)) <= 2 |C_S(t)|/N = 2/|C| <= 2 N^(-theta).

In particular p_O <= 2^(1/(2m)) N^(-theta/(2m)). This treats every automorphism type without a separate centralizer classification.

For paired kernels, the small-class estimate implies k(S)<=|B|+N/N^epsilon<=2N^(1-epsilon) (epsilon<=theta/4<=1/4). The Frobenius--Schur indicator formula for the number of involutions including identity, followed by Cauchy--Schwarz, yields |{s:s^2=1}|<=sqrt(k(S)N). Hence p_O<=sqrt(2)N^(-epsilon/2).

Combining these, there exist constants A,beta>0 depending only on n such that p_O<=A N^(-beta) for all Lie-type orbits outside a finite family. There are at most N^(n-1) kernels onto S, since generating n-tuples are counted modulo free inner conjugation. Choose k with beta*k>=n+5. The total per isomorphism type is <=A^k N^-6. The sum over Lie-type simple isomorphism types converges: there are boundedly many families per rank r and prime power q, and N>=q^(r/3) outside finite exceptions, so compare with sum_(r>=1,q>=2) q^(-2r). This includes all untwisted and twisted types, including bounded-rank exceptional groups. Finitely many exceptional small groups are harmless.

## 3. Alternating simple groups for three distinct odd primes

For A_M, M>=7, Aut(A_M)=S_M. If the kernel is fixed, t is represented by a nontrivial permutation involution with d transpositions and f fixed points, M=2d+f. Write a prescribed prime q_i=2r_i+1. A generator inverted by t has u invariant q_i-cycles and v pairs of exchanged q_i-cycles. An invariant cycle contains exactly one t-fixed point and r_i t-pairs; an exchanged pair contains no t-fixed point. Thus each such generator moves at most d/r_i fixed points of t. Transitivity of the generated group forces every fixed point to be moved by some generator. Since the primes are distinct and odd, sum 1/r_i<=1+1/2+1/3=11/6, hence 6f<=11d and 2d-f>=M/23.

For fixed t, count inverted permutations of order dividing q_i by choosing its invariant cycles and exchanged pairs. The exact number for each u,v is

    d! f! 2^(r_i u+(q_i-1)v) /
    ((d-r_i u-q_i v)! u! v! (f-u)! q_i^v),

with r_i u+q_i v<=d and u<=f. Explanation: distribute labelled t-pairs into unordered blocks of sizes r_i and q_i, assign distinct fixed points to invariant cycles, and arrange each invariant cycle in r_i! 2^r_i ways and each exchanged pair in (q_i-1)! 2^(q_i-1) ways. Order 1 is included. Using log(j!)=j log M+O(M) uniformly for 0<=j<=M, the log count is at most d log M+O(M), since r_i u+(q_i-1)v<=d. Summing polynomially many types does not change the error. Dividing the three-generator tuples by the freely acting C_{S_M}(t) of order 2^d d! f! gives at most exp((2d-f)log M+O(M)) distinct fixed kernels of this type. This division is valid because two generating tuples have trivial simultaneous centralizer in S_M; conjugating by C_{S_M}(t) preserves the kernel.

A commuting conjugate of t swaps a pairs of t-orbits, flips b individual t-pairs, and transposes c pairs of t-fixed points. Thus d=2a+b+c and 2c<=f. Its exact count for these parameters is

    d!/(a! b! c!) * f!/(2^c c! (f-2c)!).

Here c t-pairs are left pointwise fixed, and there are two compatible ways to swap each pair of t-pairs, cancelling the 2^a denominator. The size of the S_M class is M!/(2^d d! f!); the A_M conjugation orbit is the same because the centralizer contains an odd transposition. Dividing gives probability at most exp(-(a+b)log M+O(M)) for each parameter type. Since 2d-f<=4(a+b), the sum over these types gives p_O<=exp(-(2d-f)log M/4+O(M)). Five chords give expected survivors per type <=exp(-(2d-f)log M/4+O(M))<=exp(-M log M/92+O(M)), summable even after summing over d.

For paired kernels, the number of generating tuples is bounded by the product of the counts of permutations of order dividing q_i. The log of each count is at most (1-1/q_i)M log M+O(M), by the cycle-count formula. Divide by |A_M| to bound the number of kernels by exp((2-sum_i 1/q_i)M log M+O(M)). The involution fraction is <=exp(-M log M/2+O(M)), again by counting cycle types. Five chords therefore give a summable bound for paired kernels. A_5 and A_6 contribute only finitely many kernels.

With CFSG, Lie type, alternating and sporadic exhaust the nonabelian finite simple groups. Sporadic groups contribute finitely many kernels. The orbit-product criterion now proves finite probabilistic square weight for three distinct odd primes.

## 4. Infinite weight for the mixed four-factor group

For each b>=1 let d=2b and M=4d+1=8b+1. Use letters x_i,y_i,z_i,w_i (1<=i<=d) and z_(d+1). Permutations act on the right in order of application. Define

    t = product_i (x_i y_i)
    a = product_i (x_i y_i z_i)
    e = product_i (x_i y_i w_i)
    c = product_(j=1)^b (z_(2j+1) x_(2j-1) x_(2j) y_(2j) y_(2j-1))
    f_pi = product_(j=1)^b (w_(pi(j)) x_(2j-1) x_(2j) y_(2j) y_(2j-1)), pi in Sym(b).

All images and t are even. The orders are 3,3,5,5 respectively and t inverts each generator. The cycles of a,e,c connect the entire letter set, so H=<a,e,c> is transitive. The nontrivial cycles of ac are

    (x_2 y_1 z_1),
    (x_(2j-1) z_(2j+1) x_(2j+2) y_(2j+1)) for 1<=j<b,
    (x_(2b-1) z_(2b+1)),
    (y_(2j) z_(2j)) for 1<=j<=b.

Thus (ac)^4 is a single 3-cycle on D={x_2,y_1,z_1}. D meets D^a,D^e,D^c, so the connected component of D in the hypergraph of its H-translates is H-invariant; transitivity makes it the entire point set. Three-cycles with connected supports generate the alternating group: along intersecting triples one enlarges the alternating group on the existing union (if intersection is one point, conjugate the new triple by a 3-cycle in the old union to obtain a triple sharing two points with it, then enlarge twice). Hence H=A_M. Distinct pi give distinct kernels: an automorphism identifying their epimorphisms fixes a,e,c and hence fixes A_M pointwise, impossible for different f_pi.

The resulting b! kernels are inversion-invariant and their joint map is surjective. The support of t has size 4b. The probability a uniform conjugate has disjoint support is (4b+1)/binom(8b+1,4b)>=2^(-M). On disjoint support the involutions commute. For k fixed chords, independently across the b! coordinates, this sufficient event has probability at least 2^(-kM). The expected number of successes is mu_b>=L_b=b!2^(-k(8b+1)). Since L_b grows factorially, Pr(no successes)<=exp(-L_b) is summable. Indeed Chebyshev also gives Pr(X_b<L_b/2)<=4/L_b. Borel--Cantelli proves that almost surely Q_k maps onto A_M^(floor(L_b/2)) for every sufficiently large b. This proves infinite probabilistic square weight. No independence across degrees is needed.

## 5. Exact topological weight

For a finite equivariant quotient K, the map to K_ab times the product of its distinct nonabelian simple quotients is onto by the same Goursat argument. For each psi-orbit of simple kernels, prescribe one chord's coordinates to equal those of a distinguished generator surviving in one coordinate; equivariance ensures its survival in the whole orbit. Its delta-square hits that simple quotient nontrivially. Independently choose e=max_p e_p chords generating K_ab, where -4 is invertible. Thus e chords normally generate K by their squared twisted relators. Compactness over the nonempty clopen sets of tuples generating finite equivariant quotients, which have the finite intersection property by common refinements, gives e chords topologically normally generating G. A proper closed invariant normal subgroup would be detected in a finite equivariant quotient. Abelianization gives the matching lower bound. Therefore the deterministic values are 1 and 2.

## References and verification scope

- M. Jabłonowski, Topological stabilization and algebraic unknotting numbers of 2-knots, arXiv:2612.06088, Conjecture 11.1 (discrete problem).
- M. Larsen, P. H. Tiep, Uniform character bounds for finite classical groups, Ann. Math. 200 (2024), Theorem A and proof of Theorem 8.1: https://annals.math.princeton.edu/2024/200-1/p01 ; https://arxiv.org/abs/2403.09046 . The latter proof records k(S)<=27.2 q^r and the minimum-degree estimate used above.
- J. Fulman, R. Guralnick, Bounds on the number and sizes of conjugacy classes in finite Chevalley groups with applications to derangements, https://arxiv.org/abs/0902.2238 .
- V. Landazuri, G. M. Seitz, On the minimal degrees of projective representations of the finite Chevalley groups (1974).
- Writing finite simple groups of Lie type as products of subset conjugates, Prop. 3.1 (order upper bound and minimum class size), https://doi.org/10.1007/s00493-025-00155-1 .
- N. Dunfield, W. Thurston, Finite covers of random 3-manifolds, https://arxiv.org/abs/math/0502567 ; A. Lubotzky, Random generation of finite and profinite groups and group enumeration, https://annals.math.princeton.edu/2011/173-2/p04 .

The exact alternating permutation verifier was rerun locally for b=1..200 and all pi through b=7. This is a check of identities, not a substitute for the arbitrary-b proof. The Lean arithmetic bridge covers only selected exponent consequences, not character theory, CFSG, probability, or the full theorem. Full mathematical and novelty review pending. No eponym or priority claim. No assertion about discrete random words or the discrete square-weight conjecture.
