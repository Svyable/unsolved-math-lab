# Conditional Fourier barrier for signed Bonferroni rounding

**Status: written proof, not Lean-checked or independently refereed.** No solution claim, no upstream PR. This concerns Theorem G in [NEXT-TERM-GAP.md](NEXT-TERM-GAP.md) and strengthens the *error-budget* obstruction in [REFEREE-GAP.md](REFEREE-GAP.md) to an obstruction for actual signed errors. Source base: b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857. Related saturation note: https://github.com/Svyable/formal-conjectures/blob/472592c77ba55a4e2c2043690605c3556be58826/research/erdos-1103/QUANTITATIVE-SATURATION.md.

## Proposition (uniform additive rounding is false)

Let k tend to infinity, L = sqrt(k)/log(k+2), z = ceil(sqrt(2k+2)), w = 4(k+1), and Q = {p prime : z < p <= w}. For a genuine k-element positive squarefree-sum seed A (diagonals included), put F_p = {0} union (-A mod p^2), g_p = |F_p|/p^2, lambda = sum_Q g_p, Pi = product_Q (1-g_p), and m = least odd integer >= e^2 lambda + 3. Write B_j(g) = sum_{i=0}^j (-1)^i e_i(g). 

For either choice j = m or j = m+1 there exist, for every sufficiently large k, a seed A, a prime w < q < 2w, a forbidden class b mod q^2, and an integer P with log P = Theta(sqrt(k)) such that the following holds. Choose either progression modulus D = 4q^2 (no small-prime CRT cost) or D = Wq^2, W = 4 product_{3<=p<=z} p^2 (the original conditioned sieve). The seed may depend on this choice and on j, but not on window length. The progression is in the seed's mod-4 class, and in the second case passes every small-prime test.

For each integer 1 <= N <= (P-1)/2 there are starts X >= max A, with X = b mod D, at which the signed j-th Bonferroni count in (X,X+DN] minus N B_j(g) is at least N exp(-C L), and other such starts at which it is at most -N exp(-C L). Here and throughout C is absolute. For the exact middle-prime survivor count the same assertion holds with main term N Pi. When D = 4q^2 it also holds with the small-prime indicator included in either count and the main term multiplied by delta_s = product_{3<=p<=z}(1-g_p), which is bounded below by an absolute positive constant for these seeds.

In particular at N=(P-1)/2 the required absolute additive error is exp(Omega(sqrt(k))) on BOTH sides. This applies to the odd lower truncation and, separately, the even upper truncation used for tail classes. Even without fixing a CRT class at small primes, D is polynomial in k in the first variant.

## Proof

### 1. Prescribe genuine seed profiles

Let U be the primes in [4 sqrt(k),5 sqrt(k)] and n=|U|. For large k, U is contained in Q. Prescribe |A mod p^2|=k for p in U, and |A mod p^2|=1 for every other odd prime p<=w and for q. At all singleton primes take the seed image {1}. Choose q in (w,2w) by Bertrand's postulate. Require the seed to be 1 mod 4. Thus g_p=(k+1)/p^2 on U and 2/p^2 on Q minus U. These cardinalities determine lambda, m and j before the actual residues are chosen. By the prime number theorem, n=Theta(L). Also

    n(k+1)/(25k) <= lambda <= n(k+1)/(16k) + O(1/sqrt(k)).

Consequently j=Theta(L) and j<=n for sufficiently large k (e^2/16<1). Fix any J subset U of size j, and put P=product_{p in J} p^2. Then log P=Theta(sqrt(k)).

Fix D as in the proposition. Choose b=1 mod 4 and b=-1 mod q^2, and, if D=Wq^2, b=1 mod p^2 for odd p<=z, by CRT. These small-prime classes pass for the prescribed singleton seed images. In both variants the q-class is forbidden because all a in A are 1 mod q^2.

For p in J put c_p=(P/p^2)^(-1) mod p^2 and choose the forbidden image

    F_p = { D c_p^(-1) h mod p^2 : 0<=h<=k }.

The corresponding seed image is the negative of its nonzero part. It contains k distinct nonzero residues and no opposite pair, since D is invertible mod p^2 and 2k<p^2. At p in U minus J take the seed image {1,...,k}, also compatible.

These simultaneous profiles occur in a genuine seed by the profile-realization argument in REFEREE-GAP.md, section 2. For completeness: assign k rows of residue tuples, surjectively in every prescribed column. Realize the rows in order as positive integers increasing above the previous maximum. At unprescribed primes up to an auxiliary cutoff choose any legal residue; such a residue exists because the earlier seed has no zero or opposite pair modulo odd prime squares. Choose the cutoff large enough that (k+1) sum_{p>cutoff} p^(-2) < 1/2. The combined fixed progression has modulus V. Up to Y, once Y exceeds the preceding maximum, the number of its members spoiled at larger primes is at most

    (k+1) ( (Y/V) sum_{p>cutoff} p^(-2) + sqrt(2Y) ).

This follows by counting each forbidden class in the progression, with rounding at most one, and no relevant prime above sqrt(2Y). Divide by Y/V and let Y tend to infinity with V fixed. More than enough legal choices remain. Induction realizes all rows. No bound on the resulting max A is claimed.

### 2. A forced Fourier coefficient

Work in the progression coordinate x=b+Dt. For p in Q let f_p(t)=1_{x mod p^2 in F_p}, a periodic 0/1 function of period p^2. Set

    h_j(t) = sum_{I subset Q, |I|<=j} (-1)^|I| product_{p in I} f_p(t),
    h_*(t) = product_{p in Q} (1-f_p(t)).

They have common period T=product_{p in Q} p^2 and means B_j(g) and Pi by CRT. If small primes are not fixed and we include them, multiply by s(t)=product_{3<=p<=z} (1-f_p(t)), extending T by their squared primes. Their mean factor is delta_s=product(1-2/p^2)>c>0 (convergence of sum p^-2). Their factors are independent of Q and J in the complete-period average.

For a T-periodic function h write

    hat h(1/P) = (1/T) sum_{t mod T} h(t) exp(-2 pi i t/P).

Since P divides T, this is a nonzero character. CRT factors the character into exp(-2 pi i c_p t_p/p^2) on p in J, with t_p=t mod p^2, and the trivial character at all other primes. Any monomial missing even one prime of J has coefficient zero. Since |J|=j, exactly ONE term contributes to the j-th signed polynomial:

    hat h_j(1/P) = (-1)^j product_{p in J} alpha_p,
    alpha_p = (1/p^2) sum_{t_p mod p^2} f_p(t_p) exp(-2 pi i c_p t_p/p^2).

By the chosen F_p, the allowed t_p in this sum are c_p^(-1)h - b D^(-1) mod p^2, 0<=h<=k. Therefore

    |alpha_p| = (1/p^2) |sum_{h=0}^k exp(-2 pi i h/p^2)| >= (k+1)/(2p^2) >= 1/50.

Indeed every summand has real part >= cos(pi/8)>1/2 because p^2>=16k. The translation by b only changes the phase. This explicitly tracks the dilation D, including the q^2 conditioning.

For the exact sieve,

    hat h_*(1/P) = (-1)^j product_{p in J} alpha_p
                             product_{p in Q minus J}(1-g_p).

Since g_p<1/2 and lambda=O(L), this last product is >= exp(-2lambda). Thus in either case |hat h(1/P)| >= exp(-C L). Multiplication by s(t), when desired in the first variant, multiplies this coefficient and the mean by delta_s, not by a small-prime CRT penalty.

### 3. Transfer the mode to actual signed interval error

For either h, with complete-period mean mu, let

    E_N(u)=sum_{i=1}^N h(u+i)-N mu.

Its mean over u mod T is zero and its Fourier coefficient at 1/P equals hat h(1/P) times sum_{i=1}^N exp(2 pi i i/P). For 1<=N<=P/2 the latter has magnitude

    sin(pi N/P)/sin(pi/P) >= 2N/pi.

Hence |hat E_N(1/P)| >= (2N/pi) exp(-C L). For a real mean-zero periodic function E, |hat E| <= average |E| = 2 average E_+ = 2 average E_-; therefore both max E and max(-E) are at least |hat E|/2. Apply this to E_N. Take X=b+Du at either witnessing phase, adding arbitrary multiples of DT to X to ensure X>=max A. The integer window (X,X+DN] contains exactly the N progression points used in E_N, so its main term is exactly N mu, with no endpoint rounding. At N=(P-1)/2, log N=Theta(sqrt(k)) whereas L=o(sqrt(k)), proving the asserted exponential lower bound on both signs. QED.

## Scope / what this kills

* The absolute triangle-inequality budget R in the existing proof is not merely an artifact that can always be replaced by exp(O(L)) through signed cancellation: even the actual signed sum has a forced Fourier mode of exponential interval discrepancy. In the tail application use j=m+1 and the positive error; in the main lower sieve use j=m and the negative error (seeds may differ). The original W is unnecessary for the counterexample: the modulus 4q^2 is polynomial, and the small-prime pattern can be counted as an indicator.
* More quantitatively the lower bound is N exp(-C L) at every length N<=P/2 for some start. In particular uniform additive discrepancy with a fixed exponent in L cannot hold across all lengths. Exact survivor counting has the same obstruction to a uniform absolute discrepancy bound.
* This does NOT rule out relative-error plus additive-error estimates. The exact coefficient divided by Pi is a product of |alpha_p|/(1-g_p), exponentially small in L in this construction. The Fourier argument only guarantees a deficit of size N exp(-C L); it does not show an empty window, or a deficit exceeding the fixed relative slack of the original Bonferroni inequalities. It does not disprove Lemma S, constrain the gap at X=max A, or bound max A of the realizing seeds. In particular a bound allowing an error depending on M is not contradicted.
* Next useful analytic target: a one-sided estimate with fixed multiplicative slack plus exp(O(L)) additive error, **uniform under x=c mod q^2**, using H/q^2 in the main term, not H. The present barrier says a proof must exploit such slack, a restricted range of lengths/starts, M-dependence, or a different sieve weight. It is not a proof that any of those routes succeeds.

## Computation and heuristic

None used. This is an asymptotic construction, not a finite numerical witness; no computational replay is claimed. All estimates are analytic (CRT, elementary character orthogonality, geometric series, PNT, Bertrand). No interval-counting Lean lemma was modified.