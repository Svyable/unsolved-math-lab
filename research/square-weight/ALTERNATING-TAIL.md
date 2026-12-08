# Square-weight orbit product and alternating-tail obstruction

Status: proof draft / needs-check; independent novelty and mathematical review pending. AI-assisted research for Sven Hardy Benson. The discrete square-weight conjecture remains open.

## Statements

For P a free product of cyclic groups of odd prime orders q_i, G its profinite completion, and psi factorwise inversion, let Q_k be the quotient by the closed normal closure of squares of h_j^{-1}psi(h_j), with k independent Haar-uniform chords. Write e_p for multiplicities of prime p.

For each psi-orbit O of kernels of nonabelian finite simple quotients, let p_O be the probability that one squared twisted relator vanishes in that orbit. Then, for k >= max e_p,

Pr(Q_k=1) = [prod_p prod_{j=0}^{e_p-1}(1-p^{j-k})] prod_O (1-p_O^k).

For a paired kernel orbit with quotient S, p_O = #{s in S:s^2=1}/|S|. For a fixed orbit with induced involutive automorphism alpha, p_O = #{g in S:[alpha,alpha^g]=1}/|S|, interpreting g as an inner automorphism. Each p_O<1. Positivity is equivalent to convergence of sum_O p_O^k (and k >= max e_p).

Proof: finite distinct nonabelian simple kernels have full direct-product image by Goursat and induction. Including the abelianization preserves surjectivity since the simple product is perfect. Haar pushforward gives independence. Paired coordinates exchange under psi and their difference is uniform. In fixed coordinates the squared relation is equivalent to commuting involutions. A surviving distinguished generator has odd order and yields a nontrivial (-4)th power, so p_O<1. Abelianization contributes the full-row-rank matrix probability. Take the countable limit of finite sets of tests. A nontrivial profinite quotient has a finite simple quotient.

## Alternating-tail theorem

For C3*C5*C7, and indeed any three distinct odd primes, five random chords have positive probability of simultaneously eliminating every alternating simple quotient and the abelianization; almost surely only finitely many alternating simple quotient kernels survive. This is NOT a bound for all finite simple groups or the discrete conjecture.

For m>=7, Aut(A_m)=S_m. A fixed kernel is implemented by a nontrivial involution t with d transpositions and f fixed points, m=2d+f. A generator of prime order dividing q=2r+1 can move at most d/r fixed points of t: a t-invariant q-cycle uses r t-pairs and one fixed point. Transitivity gives f<=d+d/2+d/3=11d/6 for the three smallest distinct odd primes. Thus 2d-f>=m/23.

Fix t. An inverted generator consists of u invariant q-cycles, v exchanged pairs of q-cycles, and fixed points. The exact count is

d! f! 2^(ru+(q-1)v) / ((d-ru-qv)! u! v! (f-u)! q^v),

where ru+qv<=d and u<=f. Allocate pairs and leaves, then use r!2^r arrangements per invariant cycle and (q-1)!2^(q-1) per exchanged pair. For 0<=j<=m, log(j!)=j log m+O(m). The count exponent is ru+(q-1)v<=d. Dividing three generator choices by the freely acting centralizer of t, of order 2^d d! f!, bounds the number of fixed kernels of this type by exp((2d-f)log m+O(m)).

A commuting involution conjugate to t has a swaps of t-pairs, b flips of individual t-pairs, c transpositions on t-fixed points; d=2a+b+c, 2c<=f. The count for each type is

d!/(a! b! c!) * f!/(2^c c! (f-2c)!).

Divide by the conjugacy class size m!/(2^d d! f!). Conjugation by A_m is transitive on this class because the centralizer of t contains an odd transposition. Each probability summand has log exponent -(a+b)log m+O(m), and 2d-f<=4(a+b). Thus after five chords the expected number of surviving fixed kernels per type is bounded by exp(-(2d-f)log m/4+O(m)) <= exp(-m log m/92+O(m)).

For paired orbits, the number of kernels is bounded by exp(beta*m log m+O(m)), beta=2-sum 1/q_i<2: count q-cycle permutations and divide by |A_m|. The proportion of elements squaring to identity is <= exp(-m log m/2+O(m)), so the paired contribution is also summable for five chords. Exceptional degrees m=5,6 are finite. The restricted orbit product is positive, and Borel–Cantelli proves finitely many survivors almost surely.

## Verification and limitations

The arithmetic margin is isolated in formalization/lean/SquareWeightArithmetic.lean. The combinatorial and analytic proofs are not formalized there. Local exact Python tests checked the commuting formula for 35 types through degree 10 (13,231 involutions) and the inverted-generator formula for 72 types through degree 8 (225,089 permutations). These tests are not a proof. A separate pinned Lean replay workflow is configured; no successful replay is asserted in this note.

Prior art: Michał Jabłonowski, arXiv:2612.06088, Conjecture 11.1; Dunfield–Thurston, https://arxiv.org/abs/math/0502567 (simple quotient independence); Lubotzky, https://annals.math.princeton.edu/2011/173-2/p04 (random generation and enumeration). The novelty of these particular estimates has not been established.

Next target: fixed-kernel automorphisms of finite simple groups of Lie type. Their orbit probabilities determine the remaining convergence issue. Maintain a separate direct attack on the discrete conjecture.
