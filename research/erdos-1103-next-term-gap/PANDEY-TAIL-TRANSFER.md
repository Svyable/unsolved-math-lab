# Large-square tail transfer using Pandey: a lower-only finite-sieve target

**Status:** written, self-checked, literature-dependent analytic reduction; not Lean-checked or independently refereed. No solution or novelty claim. This is a research-branch note. It concerns ordinary legal extensions, not the stronger saturation update.

Inputs: [TAIL-LOCALIZATION.md](TAIL-LOCALIZATION.md), [BLOCK-DUAL-BARRIER.md](BLOCK-DUAL-BARRIER.md), and M. Pandey, [Squarefree numbers in short intervals, arXiv:2401.13981v2, Section 2.1, proof of Theorem 1.1, equations (4)-(5)](https://arxiv.org/html/2401.13981v2). In particular we use the large-square-divisor estimates in the proof, not an inference from the squarefree-count asymptotic alone. The source was inspected in HTML. The exponent eta is the sufficiently small positive constant in that argument; we do not claim an explicit numerical value.

## 1. Results

There exist absolute constants C>0 and eta>0 such that for every size-k nonempty positive squarefree-sum seed A (including diagonals), M=max A, and integer X>=M, a legal extension exists in (X,X+H] with

    H <= exp(C sqrt(k)) + C X^(1/5-eta).

In particular the height-dependent coefficient is absolute, rather than exp(O(sqrt(k)/log(k+2))). The old intrinsic exponent persists.

More importantly, the remaining problem can be expressed as a **lower-only finite-sieve bound** at a density-dependent, height-independent cutoff. With F=k+1, w=4F, and mu the odd-prime product density through w, put

    Y=ceil(K F/mu)

for a sufficiently large absolute K fixed below. Let S_Y(X,H) count x in (X,X+H] in the common mod-4 seed class, passing every odd prime-square test up to Y. Suppose uniformly over genuine seeds and integer X>=M,H>=1,

    S_Y(X,H) >= H mu/8 - E(k).

Then there is a legal extension in a window of length

    H = O(E(k)/mu + exp(O(sqrt(k)/log(k+2))) + X^(1/5-eta)).

Thus E(k)=exp(O(sqrt(k)/log(k+2))) would imply the user's target, in fact in the stronger additive form

    H <= exp(C sqrt(k)/log(k+2)) + C X^(1/5-eta).

No individual conditional estimate at a prime ell>Y is needed in this transfer. For ell<=Y, the hypothesis integrates the tests into one lower count. This is not a proof of that lower count at the target error scale. Its larger cutoff is explicitly accounted for in section 4; the baseline does not put Y into the Bonferroni parameter Phi.

## 2. Large-square tail lemma

Choose eta>0 sufficiently small as in Pandey's proof of Theorem 1.1, reducing it in that proof if needed so that eta<1/25. Put theta=1/5-eta>0. There are absolute C0>=1 and T0>=2 such that for real T>=T0, integer H>=T^theta, and integer Y>=1,

    B(T,H;Y) := sum_(d integer >Y) [floor((T+H)/d^2)-floor(T/d^2)]
              <= C0 H (1/Y + T^(-eta)).

This counts all large square-divisor incidences, including composite d, not merely the numbers having such a divisor. It therefore suffices for an upper bound on the number of forbidden candidates, without any assumptions on their other residues.

**Proof.** First take h=ceil(T^theta), U=T^(2eta). In Pandey's notation the starting divisor scale D_-=h/U. In the proof of Theorem 1.1 the estimates for dyadic D between D_- and 2 sqrt(T) give #D_[D,2D] << h/U uniformly, where #D_[D,2D] counts d in that range with some integer m satisfying md^2 in [T,T+h]. See equation (5) and the paragraph completing its remaining ranges using (4). This is a bound on the actual divisor hits, not on a signed Mobius sum. For d>4h/U, we have d^2>h for sufficiently large T because theta>4eta. So each such d contributes at most one incidence to B, and summing the dyadic estimate yields

    sum_(d>4h/U) [floor((T+h)/d^2)-floor(T/d^2)]
      << (h/U) log T << h T^(-eta).

All relevant dyadic blocks lie between the indicated starting scale and O(sqrt T), since md^2<=T+h. The factor 4 absorbs dyadic endpoints. For the remaining d with Y<d<=4h/U, direct counting gives at most h sum_(d>Y) d^(-2)+O(h/U)<=h/Y+O(h/U). This proves the assertion at h=ceil(T^theta), uniformly in Y. Increasing the absolute T0 handles fixed thresholds.

If T^theta<=H<=T, cover (T,T+H] by successive intervals of length ceil(t^theta) starting at t, beginning with t=T, stopping after the first interval reaching T+H. All starts are in [T,2T], and total covered length is <=H+ceil((2T)^theta)=O(H). Summing the preceding nonnegative incidence bound on these intervals gives the assertion. The last interval may overshoot, which only increases the count. If H>T, elementary direct counting gives

    B(T,H;Y)<=H/Y+sqrt(T+H)<=H/Y+sqrt(2H)
             <=H/Y+sqrt(2) H T^(-eta),

since eta<1/2. This completes the lemma. QED.

## 3. Transfer with an absolute height coefficient

Let A be a seed as in section 1. Its elements are odd and all agree modulo 4; imposing that common class makes every new diagonal and pair sum nonzero mod 4. At odd p let F_p={0} union (-A mod p^2), f_p=|F_p|, g_p=f_p/p^2. Put mu=prod_(3<=p<=w)(1-g_p).

By the no-opposite-pair property, g_p<=min(5/9,F/p^2). Chebyshev prime counting and partial summation give

    sum_(3<=p<=w) g_p=O(sqrt(k)/log(k+2)),
    mu^(-1)<=exp(O(sqrt(k)/log(k+2))).

Fix K>=max(64 C0,64), and Y=ceil(K F/mu). The odd-prime product density mu_Y through Y satisfies

    mu_Y >= mu(1-sum_(w<p<=Y)g_p) >= 3mu/4

by the union bound for independent events and F sum_(p>w) p^(-2)<=1/4. In particular the lower count required in section 1 is only a fixed fraction of the natural product prediction H mu_Y/4. Its cutoff has log Y=O(sqrt(k)/log(k+2)); it does not depend on X or H.

Assume S_Y>=H mu/8-E with E>=1. All remaining failures are witnessed by p^2 dividing x+a for a in A union {0}, p>Y. The a=0 term accounts for diagonals since p is odd.

Set

    X_* = max(T0, (64 C0 F/mu)^(1/eta)),
    H = ceil(32 E/mu + 2 X_* + 2(64 F/mu)^2 + (2X)^theta).

If X>=X_*, apply section 2 for each shift T=X+a in [X,2X], since H>=T^theta. Dropping every other congruence condition, the total tail deletions are at most

    F C0 H(1/Y+X^(-eta)) <= H mu/32.

If X<X_*, then H>=2X_*>=2X, so T+H<=2H. Counting directly for each shift, the total tail deletions are <=F(H/Y+sqrt(2H))<=H mu/32, by H>=2(64 F/mu)^2. This also handles all bounded T and avoids any uniformity assumption on the analytic estimate at small heights.

As E<=H mu/32, the legal count is >=H mu/8-E-H mu/32>=H mu/16>0. All constants in the expression for H are absolute. Since X_*, (F/mu)^2 and 1/mu are exp(O(sqrt(k)/log(k+2))), the promised transfer follows:

    H = O(E/mu + exp(O(sqrt(k)/log(k+2))) + X^theta).

The coefficient on X^theta is an absolute constant. This follows from Pandey's power saving in the relative tail count: the k-dependent threshold X_* is paid in the additive term instead. No cutoff or hidden constant depending on the seed height enters E.

## 4. Baseline lower count: no hidden new exponential loss from Y

A direct Bonferroni expansion through Y would be a poor idea: the large cutoff could inflate Phi and log R. Instead use the all-odd-prime Bonferroni stage from TAIL-LOCALIZATION.md only through w=4F.

Set lambda=sum_(3<=p<=w)g_p, Phi=sum_(3<=p<=w) f_p, m the least odd integer >=e^2 lambda+3, R=sum_(j=0)^(m+1) Phi^j/j!. Then log R=O(sqrt(k)), because Phi<=4F^2 and lambda=O(sqrt(k)/log(k+2)). The product comparison mu>=exp(-3lambda) bounds the next elementary symmetric sums by mu/8. Thus the original CRT count + Bonferroni argument gives

    S_w(X,H) >= (7/8) H mu/4 - R,
    S_(w;ell,c)(X,H) <= (9/8) H mu/(4 ell^2) + R

for every prime ell>w, including when H/(4 ell^2)<1. In the conditioned count the residue progression modulus is 4 ell^2; the same absolute budget R applies. This explicitly keeps the conditioning legitimate, rather than invoking the small-prime maximum gap.

Remove from S_w all failures at w<p<=Y, using the conditional upper estimate in at most F forbidden classes per prime. Summation gives

    S_Y(X,H) >= (19/32) H mu/4 - (1+FY)R
              >= H mu/8 - (1+FY)R.

So E=(1+FY)R is a valid unconditional baseline, with log E=O(sqrt(k)), and Y has not entered Phi or R. Inserting it into section 3 gives the main bound of section 1.

This does not remove the existing conditional cost for the baseline proof. It shows precisely that an independent future proof of the lower-only S_Y estimate suffices, and that changing the cutoff does not create a new asymptotic loss in the current baseline. The block-dual barrier still applies to absolute-error weights on the larger sieve (which contains the same middle-prime blocks); changing the cutoff does not evade it.

## 5. Research implications and limits

* The genuine positive result is a stronger every-seed window bound, with a height exponent below 1/5 and an absolute height coefficient, plus a sufficient lower-only finite-sieve statement.
* Pandey's deep analytic input is essential to the exponent as stated. This note does not reprove it or claim novelty for single-shift squarefree estimates. The tail transfer to simultaneous shifted sums is the work here.
* The only remaining exponential loss is the intrinsic finite-sieve error. Neither the Fourier barrier nor the block-dual barrier is contradicted. Neither the new height exponent nor the change to a larger finite cutoff proves the required lower count at E=exp(O(sqrt(k)/log(k+2))).
* For any fixed theta'>theta, the target is now proved on the restricted large-height regime M>=exp(C_theta' sqrt(k)), with a suitable constant. This leaves intermediate and small heights unresolved; no claim that the restriction is harmless.
* A recent explicit/formalized short-interval preprint arXiv:2608.06682 was identified, but its HTML proof was not available in this session. We do not use its numerical exponents or any unverified bound from it.
* No computation, finite witness, upstream PR, solution, priority, or Lean verification claim.
