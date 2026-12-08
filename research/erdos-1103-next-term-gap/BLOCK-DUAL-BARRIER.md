# Block-dual barrier for absolute-error CRT sieves

**Status: written analytic proof, self-checked, not Lean-checked or independently refereed. No priority or solution claim.** Research-only. No computation or finite numeric seed/window is asserted. This strengthens the scope of [FOURIER-DISCREPANCY-BARRIER.md](FOURIER-DISCREPANCY-BARRIER.md), not its conclusion about actual discrepancy: it rules out an entire class of *proof budgets*, even allowing fixed relative slack. The desired gap and the inequalities in [TAIL-LOCALIZATION.md](TAIL-LOCALIZATION.md) remain open.

## 1. Exact scope and proposition

Fix any constants alpha>0, beta>=1. For all sufficiently large k there is a genuine k-element positive seed A with all pair sums including diagonals squarefree with the following property.

Set F=k+1, z=ceil(sqrt(2F)), w=4F, and let P denote the odd primes <=w if working modulo q=4, or the middle primes z<p<=w if working modulo q=W=4 prod_(3<=p<=z) p^2 in a legal small-prime class. The same seed works in both cases. Let Omega=prod_(p in P) Z/p^2 Z, with uniform product probability law P0. Write F_p={0} union (-A mod p^2), g_p=|F_p|/p^2 and V={all coordinates avoid F_p}; mu=P0(V).

A CRT cylinder C_(J,r) fixes one residue r_p at each p in J subset P. The empty cylinder is allowed. A pointwise sieve weight is any real-valued function

    T = sum_(J,r) a_(J,r) 1_(C_(J,r))

with real coefficients. Repeated cylinders may be merged. Allow arbitrary residue choices (not just forbidden residues), arbitrary signed coefficients, and arbitrary dependencies on seed, q, interval start, length or imposed larger-prime class. Its classwise absolute rounding budget is

    R_abs(T) = sum_(J,r) |a_(J,r)|.

The interval-count lemma supplies |count(C) - N P0(C)|<=1 for each cylinder, where N=H/q is the progression length in units of the modulus. Bounding all these errors independently in absolute value gives R_abs(T). For event weights using forbidden-set intersections this expands to the usual sum |lambda_J| prod_(p in J) f_p. This definition describes the specified proof method, not a lower bound on the actual signed discrepancy.

If either
    T <= 1_V pointwise and E_P0 T >= alpha mu,
or
    T >= 1_V pointwise and E_P0 T <= beta mu,
then

    R_abs(T) >= exp(c_(alpha,beta) sqrt(k))

for all sufficiently large k, with a positive constant (the threshold may depend on alpha,beta).

This remains true in a progression with any additional fixed congruence x=c mod ell^2, for every prime ell>w and every c, including forbidden c=0. The progression modulus changes to q ell^2 but the law P0 and all cylinder errors stay the same. No restriction on seed height is proved or needed for this proof-budget obstruction.

## 2. Genuine seed and block construction

For all odd primes p<=w prescribe the seed residue set {1,...,min(k,(p^2-1)/2)} modulo p^2, and common class 1 mod 4. These are nonzero, contain no opposite pair, and have size <=k. Apply the genuine-profile realization lemma in [the pinned referee audit](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md). In particular for each p in B={z<p<=2z}, contained in both active prime sets P, we have |F_p|=F, g_p=F/p^2>=1/18, and g_p<1/2. The lower bound follows from z<=1.5 sqrt(2F) for k>=1 and p<=2z.

The PNT gives |B|=Theta(sqrt(k)/log(k+2)). Divide B into b=floor(|B|/18) disjoint blocks B_i of size 18; discard leftover primes from the block construction only, not from the sieve. Let V_i be the event of surviving the block, s_i=P0(V_i). Then 0<s_i<=(17/18)^18<1/2. Define

    h_i = 1 on V_i,  -s_i/(1-s_i) off V_i.

Under P0 these block functions are independent, each has mean zero, and each has absolute value <=1. Thus K=prod_i h_i has mean zero and |K|<=1. On V, K=1.

Define probability laws P_- and P_+ by their densities 1-K and 1+K relative to P0. They are nonnegative and integrate to one. They satisfy P_-(V)=0 and P_+(V)=2mu.

For any CRT cylinder C fixing residues at primes J, if J misses an entire block then E_P0[1_C K]=0 by independence of the untouched block. Thus P_-(C)=P_+(C)=P0(C). Otherwise J touches all b blocks and necessarily |J intersect B|>=b. In that case

    |P_±(C)-P0(C)| <= P0(C) = prod_(p in J) p^(-2) <= z^(-2b).

In particular every intersection on fewer than b band primes is indistinguishable under all three laws. This holds for arbitrary exact residues, not only event intersections.

## 3. Lower weight barrier

If T<=1_V, then E_(P_-) T <=0. If E_P0 T >=alpha mu, subtraction and expansion into cylinders yield

    alpha mu <= E_P0 T - E_(P_-) T
              <= z^(-2b) sum_(J,r) |a_(J,r)|.

Therefore R_abs(T) >= alpha mu z^(2b). In fact the same bound applies to the coefficient mass of only those cylinders touching all blocks. This proves a necessary high-order interaction, not merely a lower bound for one particular choice of weights.

For 1<=beta<2, the same argument with P_+ gives R_abs(T)>=(2-beta) mu z^(2b) for an upper weight T>=1_V of mean at most beta mu. For arbitrary fixed beta use section 4.

The seed legality bound g_p<=5/9 on all odd primes and g_p<=F/p^2 above z gives, by Chebyshev prime counting and partial summation, sum_(p in P) g_p=O(sqrt(k)/log(k+2)) and mu>=exp(-O(sqrt(k)/log(k+2))). On the other hand 2b log z=Theta(sqrt(k)) by the PNT. Hence each displayed lower bound is exp(Omega(sqrt(k))) for fixed positive slack constants. This is true whether or not the fixed small-prime CRT cost has been removed.

## 4. Upper weights: arbitrary fixed multiplicative slack

Choose an integer t>=1 with 2^t>beta, depending only on beta. Partition t*b' of the original blocks into t disjoint groups of b'=floor(b/t) blocks apiece; leave remaining blocks unused. In each group j let K_j be the product of its h_i. Set

    dP_star = prod_(j=1)^t (1+K_j) dP0.

The factors are independent under P0, nonnegative and have mean one, so this is a probability law. Its density is bounded between 0 and 2^t. On V every K_j=1, giving P_star(V)=2^t mu.

If a cylinder J misses at least one whole block in every group, conditional independence under P0 (given that cylinder) makes each E[1+K_j | C]=1. Therefore P_star(C)=P0(C). Otherwise J touches all b' blocks of at least one group, so P0(C)<=z^(-2b') and

    |P_star(C)-P0(C)| <= (2^t-1) z^(-2b').

For T>=1_V and E_P0 T<=beta mu, it follows that

    (2^t-beta) mu <= E_(P_star) T - E_P0 T
                 <= (2^t-1) z^(-2b') R_abs(T).

Again R_abs(T)>=exp(Omega_beta(sqrt(k))). Thus allowing any fixed multiplicative inflation of the conditional upper main term cannot rescue classwise absolute rounding.

## 5. Stronger interpretation: fractional pseudo-count certificate

For any real N in (0,z^(2b)], assign nonnegative fractional masses N P_-(omega) on all CRT residue tuples omega. The total mass is N. Every cylinder count is within one of the product prediction N P0(C), because section 2 gives a deviation <=N z^(-2b)<=1, and the survivor mass is exactly zero.

Thus the collection of *all* independently bounded CRT cylinder errors, even combined with nonnegativity and total mass, is insufficient as a real-valued marginal relaxation to imply a positive survivor count on this scale. This is a certificate for the relaxation, not an actual integer window: counts need not be integers, and may not be realizable by consecutive integers. It does not say that integrality or the deterministic dependence of floor errors could not yield a better bound.

For the positive dual the analogous statement holds for N<=z^(2b) with survivor mass 2N mu. For arbitrary upper slack beta, take N<=z^(2b')/(2^t-1) and use P_star; the survivor mass is 2^t N mu.

In a conditioned window N=H/(q ell^2). Since CRT retains the same product law on active primes, the entire certificate and weight lower bounds hold unchanged. In particular ell in the localized range w<ell<=ceil(16F/mu) (when needed) introduces no workaround for this barrier. All CRT cylinders are attainable over the progression's full period, so global pointwise weight inequalities genuinely apply to Omega. The pseudo-count certificate does not assert that there is an actual interval realizing either dual.

## 6. What to do instead

This rules out reaching E=exp(O(sqrt(k)/log(k+2))) in the localized transfer lemma using pointwise weights with a positive fixed fraction of the exact product mean, followed solely by a sum of independent per-class absolute errors. Changing the truncation, choosing optimized real weights, allowing negative weights, dropping W, or using fixed multiplicative slack does not evade this lower bound.

It does NOT rule out cancellation across actual CRT remainder terms, weights required to dominate only on the actual finite interval, bounds on the aggregate tail loss by a different argument, height-dependent restrictions on profiles, or proofs using the fact that the residues come from a single interval (including integrality). It is not a lower bound on true relative discrepancy; the earlier Fourier result only establishes true *absolute* discrepancy and does not settle that issue either.

A concrete next target is a signed-remainder estimate (or an interval-geometry positivity theorem) at H>=exp(C sqrt(k)/log(k+2)), together with the compatible localized tail estimate, rather than searching for better combinatorial sieve weights with the same absolute rounding architecture. The proof shows that a relative main term of the desired order necessarily involves interactions touching Theta(sqrt(k)/log k) distinct band primes in this method. Their CRT moduli exceed the hoped-for window scale by an exponential factor. One must exploit correlations among their actual floor errors or bypass those weights.

Literature context only: Konyagin, "Problems on the set of squarefree numbers", Izv. Math. 68 (2004), section 4, Lemma 5, [article](https://www.mathnet.ru/eng/im486), uses a quadratic-modulus Brun sieve with per-class discrepancy assumptions. This note is self-contained apart from the pinned seed-realization lemma and standard prime counting, and makes no novelty claim relative to the broader sieve literature. No PDF-dependent assertion is needed for the proof.

No numeric witness, heuristic inference, upstream PR, or solution claim.
