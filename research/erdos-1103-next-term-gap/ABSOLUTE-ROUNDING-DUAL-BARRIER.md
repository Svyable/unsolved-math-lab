# Absolute-rounding dual barrier and clean-tail transfer

**Status:** written proofs, self-checked; exact finite replay executed separately. The barrier is elementary; the improved tail bound uses Mayank Pandey's Theorem 1.1 as an external analytic input. Not independently refereed, Lean-checked, or a solution/priority claim. Ordinary legal extensions only. Continues [AFFINE-VARIANCE-COHERENCE.md](AFFINE-VARIANCE-COHERENCE.md), [ORTHOGONAL-POLYNOMIAL-SIEVE.md](ORTHOGONAL-POLYNOMIAL-SIEVE.md), and [MODULUS-CUTOFF-BARRIER.md](MODULUS-CUTOFF-BARRIER.md). Research branch only, no upstream PR or edits to Dot's work.

## 1. Main finding: a norm lower bound, not merely a cutoff obstruction

Let P be the odd primes <=w=4(k+1), with local forbidden residue sets F_p from an ordinary squarefree-sum seed A. Let Omega be the product of Z/p^2 Z over P, mu its uniform product law, I the indicator of avoiding every F_p, and Pi=E_mu I. A cylinder C(S,a) prescribes a particular residue a_p at each prime in S subset P (no restrictions elsewhere). The empty cylinder is the whole space. A CRT-cylinder certificate is a finite real linear combination

    L = sum_{S,a} c(S,a) 1_{C(S,a)}.
    R_abs(L) = sum_{S,a} |c(S,a)|.

The latter is the absolute one-unit-per-CRT-class rounding budget for this particular expansion. All representations, including ones obtained by combining coincident terms, are allowed. A product of forbidden-class indicators expands into these cylinders, with the usual sum of |coefficient| times the product of forbidden-class counts. The bound below applies to every such expansion.

For each k there exist genuine admissible seeds A_k such that, for any fixed c>0 and any sequence of certificates L_k satisfying L_k<=I pointwise on the entire product ring and E_mu L_k>=c Pi,

    liminf_{k->infty} log R_abs(L_k)/sqrt(k)
      >= 2 sqrt(2) + 2 log(1+sqrt(2)) = 4.591174... .

The same lower bound holds for any upper certificate U_k>=I pointwise with E_mu U_k <= (2-c) Pi, for fixed 0<c<=1. It also holds for certificates of these kinds on an additional fixed class mod q^2, q>w, with the absolute error budget counted per resulting CRT cylinder. This strengthens the previous low-modulus barrier: including high-modulus terms with tiny coefficients does not escape the norm lower bound.

The hypotheses are important. This is not a lower bound for actual interval discrepancy, and not a statement about weights whose pointwise inequalities are proved only on the specific actual interval using arithmetic structure. The certificate is required to be pointwise valid on all product residue patterns. It does not forbid signed cancellation in the sum of CRT rounding errors, counting a family of residue tuples by a sharper collective argument, or a genuinely interval-specific proof. It also does not show that the seed maxima in the realization are small.

## 2. A signed product-law perturbation

Let n>=1, 0<t<1, and integer r satisfy 1<=r<=n and r(1-t)<=nt. Consider n independent Bernoulli(t) forbidden-event bits X_i, and let J=sum X_i. Define a signed mass on each pattern x with j ones by

    Delta_t(x) = (1-t)^n (-1)^j binom(r,j)/binom(n,j)    if j<=r,
                 0                                     otherwise.

If mu_t is the reference product law, then |Delta_t(x)|<=mu_t(x), since for j<=r,

    binom(n,j)/binom(r,j) * (t/(1-t))^j
      >= (nt/(r(1-t)))^j >= 1.

The total mass at count j is (1-t)^n (-1)^j binom(r,j). Finite differences annihilate every polynomial in j of degree <r. By exchangeability, the signed mass of all-ones on a specified s<r coordinates is the signed expectation of binom(J,s)/binom(n,s), hence zero. Inclusion-exclusion gives zero signed mass for every prescribed pattern on fewer than r coordinates (including the empty pattern). Also Delta_t(0)=mu_t(0).

For arbitrary g_i>=t, g_i<1, independently flip each zero to one with probability (g_i-t)/(1-t). This coordinatewise Markov kernel maps mu_t to the independent Bernoulli(g_i) law mu and Delta_t to a signed law Delta. Pointwise domination |Delta|<=mu is preserved. Any output marginal on fewer than r coordinates depends only on the corresponding input marginal, hence vanishes. The all-zero signed mass and reference mass are multiplied by exactly the same probability of no flips, so Delta(0)=mu(0). QED.

A special one-coordinate case for any g>=1/2 is the signed mass (1-g,-(1-g)) on bits (0,1). It has zero total mass, is dominated by the Bernoulli reference law and agrees at zero. Equivalently its density relative to that law is 1 at zero and -(1-g)/g at one.

For full residue coordinates with forbidden fractions g_i, lift the signed and reference laws by sampling uniformly within each forbidden or allowed residue set conditional on its bit. Then the reference residue law is product uniform, signed domination is preserved, every specified residue marginal on fewer than r coordinates still vanishes, and the signed law agrees with the reference on every all-allowed residue pattern.

## 3. Tensor the obstructions, then dualize the absolute norm

Partition some prime coordinates into disjoint blocks B_j, each supplied with a signed law Delta_j satisfying section 2 with a threshold r_j. Tensor those signed laws with the reference laws on the remaining coordinates. Call the result Delta on Omega. Then

    |Delta|<=mu, Delta(Omega)=0,
    Delta agrees with mu on I=1.

At least one nonempty signed block is required; each such block has zero total mass. A cylinder has signed mass zero unless it specifies at least r_j coordinates in EVERY block. This follows from factorization of tensor marginals. Define Q as any lower bound for the product of the squared primes specified by cylinders meeting all those requirements.

For any cylinder C, |Delta(C)|<=mu(C)=1/product_{p in S}p^2. Thus for any real cylinder expansion P,

    |sum_Omega P Delta| <= R_abs(P)/Q.

The probability laws nu_-=mu-Delta and nu_+=mu+Delta are nonnegative and normalized. They have survivor masses 0 and 2Pi respectively.

If L<=I, E_mu L>=c Pi, then E_{nu_-} L<=0, so

    c Pi <= E_mu L - E_{nu_-} L = sum L Delta <= R_abs(L)/Q.

If U>=I and E_mu U<=(2-c)Pi, then E_{nu_+} U>=2Pi, giving the same inequality for R_abs(U). No assumptions on the signs, sizes, degrees, symmetry or cancellations of the expansion coefficients are made. This is a dual lower bound on the absolute norm itself.

## 4. Genuine seed profiles and the asymptotic constant

Take K=k+1, z=sqrt(2k+1), w=4K. Use the finite-profile realization lemma of [the pinned referee audit](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md) to realize the maximal seed residue counts at all odd p<=w, namely r_p(A)=min(k,(p^2-1)/2). For example prescribe T_p={1,...,r_p(A)} mod p^2 and the same odd class mod 4. These have no zero or opposite pair. The audit's inductive CRT and tail argument produces a positive integer seed with exactly these finite projections; no bound on its maximum is used.

Consequently g_p=(1+r_p(A))/p^2. For every odd p<=z, g_p>=1/2. Supply the one-coordinate signed law from section 2 at each such prime, forcing any nonzero cylinder marginal of Delta to include ALL head primes.

Fix a finite partition sqrt(2)=u_0<u_1<...<u_m=T. For each j=1,...,m take the medium block

    B_j={prime p>z: u_{j-1} sqrt(k)<p<=u_j sqrt(k)}.

For sufficiently large k these primes lie below w. On this block g_p=K/p^2>=1/u_j^2. Let n_j=|B_j| and choose

    t_j=1/u_j^2,
    r_j=floor(n_j/(u_j^2-1)).

For large k, r_j>=1, r_j<=n_j and the condition of section 2 holds. The PNT gives n_j~2(u_j-u_{j-1})sqrt(k)/log k, since omitting the threshold band from sqrt(2k) to z changes at most one prime. All primes in the medium block have p^2>u_{j-1}^2 k. Thus section 3 applies with

    Q=(product_{odd p<=z}p^2) * product_j (u_{j-1}^2 k)^r_j.

By the PNT,

    log Q/sqrt(k) -> 2 sqrt(2) + 2 sum_j (u_j-u_{j-1})/(u_j^2-1).

The uniform density bound in the previous notes gives log(1/Pi)=O(sqrt(k)/log(k+2)); hence log(c Pi)=o(sqrt(k)). The norm lower bound applies to the same sequence of maximal-projection seeds for every fixed partition. Taking increasingly fine fixed partitions and then T->infinity yields

    liminf log R_abs/sqrt(k)
      >= 2 sqrt(2) + 2 integral_{sqrt(2)}^infty dt/(t^2-1)
       = 2 sqrt(2) + log((sqrt(2)+1)/(sqrt(2)-1))
       = 2 sqrt(2) + 2 log(1+sqrt(2)).

Here all limits in k are taken with the partition fixed; the final supremum of the resulting bounds is legitimate without uniform mesh estimates. QED.

This lower coefficient (~4.5912) compares with the sufficient worst-case upper coefficient 4 sqrt(2) (~5.6569) of the orthogonal-polynomial construction. They bound the absolute rounding budget, not the gap or the actual signed discrepancy. The earlier hard cutoff argument alone would not imply this norm lower bound.

## 5. Conditioning, even if the full unconditional law is supplied

Let q>w be prime, let B be any nonempty set of residues mod q^2 with beta=|B|/q^2<=1/2, and independently choose the q-coordinate uniformly. For either sign define the conditional old-coordinate law as nu_+ or nu_- on each c in B and as

    (mu-beta nu_sign)/(1-beta)

on each c outside B. The latter is nonnegative because nu_sign<=2mu. This joint law has exact uniform q-coordinate and exact unconditional old-coordinate law mu. Every conditional cylinder whose modulus product is below Q has the reference marginal, since Delta annihilates it (for outside B the signed correction is a scalar multiple of Delta).

But the conditional survivor fraction on any c in B is either 0 or 2Pi. In particular the construction works for the whole forbidden set F_q of the actual seed since beta<=K/q^2<1/2. Restricting an ordinary CRT certificate to such a class, the old-coordinate absolute norm lower bound is unchanged: fixing q=c does not change the one-unit rounding cost per old CRT cylinder. The abstract laws are not asserted to be actual interval distributions.

## 6. Independent positive result: count only the clean large-square tail

A separate weakness in the previous gap proof is the unconditional union bound over all large-square multiples. We can improve it by counting only integers that already survive smaller square tests. We use Pandey's [Squarefree numbers in short intervals, Theorem 1.1, arXiv:2401.13981v2](https://arxiv.org/html/2401.13981v2) as an external theorem. There is a fixed eta>0 such that, writing theta=1/5-eta, uniformly for C_0 N^theta<=H<=N (N sufficiently large),

    sum_{N<n<=N+H} mobius(n)^2 = H/zeta(2) + O(H N^(-eta)).

We may reduce eta to at most 1/20 and shrink it further if necessary, so theta>eta and changing inclusion of endpoints costs at most O(1), absorbed in the error. Constants here depend on the fixed theorem, not on k or the seed. We have not verified the external proof in Lean.

For integers N,H,D,V>=1 with D<=V, let T_V(N,H) count n in (N,N+H] which have NO prime square divisor p^2 with p<=V, but are not squarefree. Define the truncated Mobius sum

    Z_D(n)=sum_{d<=D, d^2|n} mobius(d).

**Pointwise lemma:**

    1_{n counted by T_V} <= Z_D(n)^2 - mobius(n)^2.

If n is squarefree, the right side is zero. If n has no small square divisor, Z_D(n)=1; every d>=2 in the sum would have a prime factor <=D<=V. On a counted n the right side is therefore exactly one. For any other nonsquarefree n the right side is a square and nonnegative. This proof does not assume truncated Mobius sums have a sign.

Expanding the square and counting multiples of lcm(d,e)^2 in the interval,

    sum Z_D(n)^2 = H S_D + O(D^2),
    S_D=sum_{d,e<=D} mobius(d)mobius(e)/lcm(d,e)^2,

with the absolute error <=D^2. The unrestricted double sum converges absolutely and equals 1/zeta(2) by its Euler product. Indeed

    sum_{e>=1} lcm(d,e)^(-2)
      <= zeta(2) tau(d)/d^2,

because gcd(d,e)^2 <= sum_{a|d,a|e} a^2. Also sum_{d>D} tau(d)/d^2=O((1+log D)/D): write d=ab, split at a=D, bound the inner reciprocal-square tail by 2a/D for a<=D, and by zeta(2) for a>D. Hence

    |S_D-1/zeta(2)| <= 2 zeta(2) sum_{d>D} tau(d)/d^2
                    = O((1+log D)/D).

Combining the pointwise lemma, this computation and Pandey's theorem proves the uniform clean-tail estimate

    T_V(N,H) <= C_1 H(1+log D)/D + D^2 + C_2 H N^(-eta)

for the stated range of H. This is a count of integers, not of all pairs (q,j), and is valid only with the no-small-square condition. Dropping that condition would invalidate this comparison. The density of the individual squarefree translate cancels exactly.

## 7. Gap theorem using that tail, with a k-independent position coefficient

Use the ordinary legal-extension sieve of [ORTHOGONAL-POLYNOMIAL-SIEVE.md](ORTHOGONAL-POLYNOMIAL-SIEVE.md). Its proven written estimates, for a seed A with M=max A, X>=M and window (X,X+H], use K=k+1,w=4K,Pi the odd-prime product and R the explicit coefficient-norm upper budget. They are

    S >= 0.97 H Pi/4 - R,
    S(q,c) <= 1.03 H Pi/(4q^2) + R  for any prime q>w and class c,
    log(1/Pi)=O(sqrt(k)/log(k+2)),
    log R <= (4 sqrt(2)+o(1)) sqrt(k).

All candidates in S are in the seed's common odd class mod 4. They pass all odd primes <=w. All constants are uniform. We use these estimates without re-formalizing the interval counting.

Put B=K/Pi, take D=V=ceil(C_3 B^3) with a sufficiently large absolute C_3 so that V>=96B>=w and C_1(1+log D)/D<=1/(64B). This is possible uniformly for B>=2. Remove failures at w<q<=V by the conditioned upper estimate; their number is at most 1.03 H Pi/16+KVR since K sum_{q>w}q^(-2)<=1/4. Every remaining candidate x now has no square prime divisor <=V in each of x+a, a in A union {0}: the odd-prime exclusions are exactly these translates, and the mod-4 class handles p=2. Also 2x is squarefree iff x is squarefree when x is odd.

Choose X_0 large enough for Pandey's theorem and X_0>=(64 C_2 B)^(1/eta). Choose integer H at least

    64(1+KV)R/Pi + 64 B D^2 + X_0
      + (128*4^(1/3)*B)^(3/2) + C_0(2X)^theta + 1.

If H<X, then X>=X_0, and for each N=X+a, X<=N<=2X and C_0 N^theta<=H<=N. The far-tail loss on the remaining candidates is bounded by the sum of T_V(N,H) over these K translates. By section 6 the three terms are individually <=H Pi/64 after summing over the translates. The total sieve loss therefore leaves a positive number:

    count >= (0.97/4-1.03/16-4/64) H Pi > 0.

If H>=X, do not use Pandey's theorem. Use the elementary complementary-divisor corollary of [BALANCED-HEAD-DIVISOR-TAIL.md](BALANCED-HEAD-DIVISOR-TAIL.md), which bounds the aggregate far tail by 3 K H/V + 2 K [2(X+H)]^(1/3). The choice V>=96B bounds the first term by H Pi/32 and H>=X with the displayed H threshold bounds the second by H Pi/64. Again the total loss leaves a positive count. Thus no hidden restriction on X or H remains.

Taking H to be the ceiling of the displayed sufficient expression, all its terms except C_0(2X)^theta are bounded by exp((4 sqrt(2)+o(1))sqrt(k)) because log B,log D,log X_0=O(sqrt(k)/log(k+2)); choose X_0 as the maximum of a fixed threshold and the displayed density-dependent threshold. The previous R norm still contributes only linearly.

**Theorem (written, using Pandey):** for some fixed theta<1/5 and absolute C, every nonempty admissible positive integer seed of size k, and every integer X>=M, have a legal extension in (X,X+H] with

    H <= exp((4 sqrt(2)+o(1))sqrt(k)) + C(1+X^theta).

In particular the coefficient of X^theta is independent of k, not merely density-scale exponential. This improves the location exponent 1/3 in the earlier elementary bound. The unrestricted target with additive exponent sqrt(k)/log(k+2) is still open. This theorem imports a powerful existing result for individual squarefree translates; it is not a new proof of Pandey's theorem.

## 8. Exact replay (separate from the written proofs)

Run [absolute_rounding_clean_tail_replay.py](absolute_rounding_clean_tail_replay.py) with Python 3, standard library only. Executed locally; output:

    conditional survivor ratio 0
    conditional survivor ratio 2
    cylinders: 19683 forced zeros: 12195 survival probability: 4/315
    Möbius interval checks: 14400

The tensor replay uses two saturated-type one-coordinate blocks and two heterogeneous medium blocks, tests every ternary partial assignment of the nine bits, exact signed domination and conditional mixtures. It is a finite probability-model check, not a witness of an actual bad interval. The Mobius replay tests the pointwise clean-tail comparison summed over small actual integer intervals, not Pandey's asymptotic. Seed realization and asymptotic constants are proved on paper. The actual seed maxima remain uncontrolled.

## 9. Decision for the next attack

Stop treating coefficient optimization as a path to the requested exponent. The norm lower bound rules out that entire absolute-rounding certificate strategy at the target scale. The genuine opportunities are (i) signed collective CRT discrepancy, (ii) pointwise bounds proved only for actual windows with extra arithmetic information, or (iii) a different constructive extension using the seed's common origin. The previous coherent-mode result still obstructs universal density-linear short-step variance; it does not obstruct relative discrepancy. The clean-tail transfer supplies a stronger unconditional far-tail module for any future improvement of the finite-local sieve, but does not resolve the latter. No upstream PR, no solution claim.
