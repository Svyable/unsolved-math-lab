# Escaping the Boolean barrier: density-adaptive tail splitting and affine lower-only reduction

**Status:** written, self-checked, not independently refereed or Lean-verified. No solution or priority claim. No numerical evidence used. Companion to [BOOLEAN-SIEVE-BARRIER.md](BOOLEAN-SIEVE-BARRIER.md). The existing Theorem G and pinned referee audit are the inputs.

## 1. A density-adaptive tail lemma (unconditional implication)

Let A be a nonempty positive squarefree-sum seed, k=|A|, X>=M=max A an integer, and H a positive integer. Write K>=k+1. Fix a CRT class b mod W, and a finite medium-prime sieve (all remaining primes <=w), where every tail prime ell>w is coprime to W. Let Pi in (0,1] be the product of the medium-prime good probabilities, D=W/Pi, and w>=4K. Suppose the candidate count S in (X,X+H] in that class satisfies
    S >= alpha H/D - E,
and for each tail prime ell and forbidden residue c mod ell^2 the conditioned count is
    S_{ell,c} <= beta H/(D ell^2) + U,
where alpha>=7/8, beta<=9/8, E,U>=0. It suffices to assume the second estimate only for w<ell<=L, where
    L = max(w, ceil(8K/Pi)).
Take w=4K in applications. Each tail prime has <=K forbidden residues.

For w<ell<=L the union bound with the conditioned estimate costs at most
    beta H/D * K sum_{ell>w} ell^-2 + K U L
    <= (9/32) H/D + K U L.
For ell>L do not condition the medium sieve: each forbidden residue in the CRT progression costs at most H/(W ell^2)+1. All relevant primes satisfy ell<=sqrt(2(X+H)) because a<=X and x<=X+H. Thus the remaining loss is at most
    K H/(W L) + K sqrt(2(X+H))
    <= H/(8D) + K sqrt(2X) + K sqrt(2H).
Subtracting gives the legal count at least
    (15/32) H/D - E - K U L - K sqrt(2X) - K sqrt(2H).
In particular it is positive for
    H >= 8D(E+K U L) + 16 D K sqrt(X) + 128 D^2 K^2
(and rounding up to an integer). Each of the three error groups is at most H/(8D), leaving 3H/(32D)>0. This proof uses only the preexisting CRT counts and the elementary bound sum_{n>w} n^-2 <= 1/w.

### Concrete improvement to Theorem G

Keep the original W, Pi, K, w=4K, and Bonferroni budget R. Its lower and conditioned upper estimates have alpha=7/8, beta=9/8, E=U=R. Since L=ceil(8K/Pi), the new admissible H is
    O(W R K^2/Pi^2 + W^2 K^2/Pi^2 + W K sqrt(X)/Pi).
Compare the original O(W^2 R^2 K^2/Pi^2 + W K sqrt(X)/Pi). The absolute Bonferroni budget R now enters linearly rather than quadratically, and does not multiply the W^2 term. This is an actual bound with all parameters tracked. It does NOT change the worst-case exp(O(sqrt(k))) order, because both W and R can individually still be exp(Theta(sqrt(k))). It does not invalidate the Boolean norm barrier. It removes the gratuitous summation of R over sqrt(H) primes. The same argument applies to the saturation proof with K replaced by F=2k+1 and tail violations x-a included (positive for x>X>=M).

## 2. Affine transport of the actual seed profiles

Here no small-prime CRT class is fixed: W=1. Use the ordinary legal-extension sieve. At odd p, F_p={0} union (-R_p), where R_p is a nonempty subset mod p^2 of size <=k with zero absent and R_p intersect -R_p empty. At 2 the good residues consist of one odd class mod 4. Call these compatible profiles, and allow every prime prefix P_v={p<=v}. The audit's finite-profile realization ensures such profiles are genuine finite seed profiles. No bound on the realizing seed's maximum is used.

Let q be a prime outside a prefix and impose x=c mod q^2. The integers in an integer interval I=(X,X+H] satisfying this condition correspond to consecutive integers t under x=c+q^2 t, numbering h with |h-H/q^2|<=1. Choose s by CRT with q^2 s=c mod p^2 for every p in the prefix (including mod 4 if present). Put u=t+s. Then x=q^2 u mod p^2, so the transformed forbidden sets are q^-2 F_p={0} union (-q^-2 R_p) at odd p. They are again compatible profiles, with exactly the same cardinalities and densities. At 2, if present, q is odd and q^2=1 mod 4; the allowed odd class is unchanged. If the prefix is empty no transport is necessary. The same argument works when q=2 and the prefix is empty. Thus a conditioned count is exactly an unconditioned count for a compatible profile on an integer interval of length h, with a phase shift. All statements here are independent of any maximum M of a realizing seed; a theorem whose error depends on that M cannot be substituted without a separate bound.

## 3. Lower-only discrepancy hypothesis implies upper counts

Set K=max(3,k+1), w=4K. Suppose for every compatible profile on every prime prefix v<=w and every integer interval of nonnegative integer length H, one has the single one-sided estimate
    N_v(I) >= H Pi_v - E(k),   Pi_v=product_{p<=v}(1-f_p/p^2),
where E(k)>=0 is independent of the profiles, interval start and length. This is a conditional input, NOT proved here. For the empty prefix it holds trivially. It is enough to assume nonnegative starts: translate by a multiple of the prefix period. It is essential that the bound does not depend on the maximum of a seed realizing the profile.

Let P=P_w with product Pi. Partition the complement of the passing set by the first prime p at which a point fails and then its forbidden residue c. For each such part, the previous prefix must pass, and x=c mod p^2. Affine transport and the assumed lower count show that this part has size at least
    (H/p^2) Pi_{<p} - (E+1).
These parts are pairwise disjoint and exhaust the complement. Summing and using the telescoping identity
    sum_{p<=w} (f_p/p^2) Pi_{<p} = 1-Pi
gives
    N_w(I) <= H Pi + (E+1) sum_{p<=w} f_p.
Use affine transport once more for an extra prime ell>w and an arbitrary residue c to get
    N_w(I;ell,c) <= H Pi/ell^2 + U,
    U = 1+(E+1) sum_{p<=w} f_p.
This controls the *actual* conditioned count, uniformly in ell and c, without a separate upper-sieve hypothesis. The cost is at most polynomial in k: sum f_p<=Kw=4K^2. No relative lower-count error is sufficient for this derivation unless it is small compared with Pi; a fixed relative deficit eta would become a deficit of order H(1-Pi) in the complement calculation. A max-gap assertion is even weaker and is not sufficient.

## 4. Exact sufficient input for the target

Uniformly for all compatible profiles, log(1/Pi)=O(sqrt(k)/log(k+2)). Indeed the p=2 factor is 1/4; for odd p<=sqrt(2K), f_p<= (p^2+1)/2 gives a bounded per-prime log loss, and for p>sqrt(2K), f_p/p^2<=K/p^2<1/2, so log loss is at most 2K/p^2. Chebyshev bounds and partial summation give the claimed scale (adjust constants for bounded k).

If the one-sided unconditioned estimate in §3 can be proved with E(k)=exp(O(sqrt(k)/log(k+2))), then U is also on that scale, and L=ceil(8K/Pi) is on that scale. The tail lemma, with W=1, alpha=beta=1, proves
    H = exp(O(sqrt(k)/log(k+2))) * (1+sqrt(M)).
Thus theta=1/2 suffices. The lower estimate is required only up to w=4K, not the exponentially larger L; L is solely a tail summation cutoff, and its cost is explicit in H. The extra prime-square estimate does not have to be independently proved. Unlike a small-prime max-gap bound, this input tracks additive count error.

This reduction is not a proof of that input, and absolute Boolean-polynomial estimates are still obstructed by the companion note. The open analytic problem is now a one-sided additive discrepancy theorem for unconditioned compatible profiles up to polynomial prime cutoff, uniform in the interval and profile. A harmonic or other arithmetic method proving such a theorem would automatically deliver the conditioned upper bound and the desired next-term gap.

## 5. Boundaries

No bound on actual discrepancy is claimed beyond the original theorem's inputs. No numerical experiment, finite witness or replay is necessary. The unconditional improvement in §1 is in explicit parameter dependence, not the asymptotic exponential order. The conditional reduction in §§2–4 eliminates the need for a separate conditional upper-sieve input but strengthens the lower input to additive accuracy; this is a real requirement, not a consequence of max gaps or fixed-fraction main terms. No changes to Lean or upstream PR.
