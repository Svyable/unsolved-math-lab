# Local-scale resonance and a cofactor tail improvement

**Status:** written mathematical proof, self-checked; not Lean-verified or independently refereed. No solution or priority claim. Continues [ACTUAL-DISCREPANCY-OBSTRUCTION.md](ACTUAL-DISCREPANCY-OBSTRUCTION.md) and [AFFINE-TAIL-REDUCTION.md](AFFINE-TAIL-REDUCTION.md). This note gives a sharper obstruction at the actual target window scale and a separate unconditional improvement in the dependence on the seed maximum. It does not establish a fixed-fraction lower count.

## 1. Resonance at a prescribed short-window scale

Let k be sufficiently large, K=k+1, and let C_k={odd primes sqrt(k)/2<p<=sqrt(k)}. Write N=|C_k| and W_all=product_{p in C_k} p^2. By PNT, N=Theta(sqrt(k)/log k) and log W_all=Theta(sqrt(k)). Fix any integer 1<=H<=W_all/2, and any finite prime prefix v>=sqrt(k). Order C_k increasingly and let B consist of the first t primes, with t the least positive integer for which Q=product_{p in B} p^2>=2H. Then
    t <= ceil(log(2H)/log(k/4)).
(The bound follows because every p^2>k/4, and if that many primes are not available, t<=N already.)

**Lemma.** There is a genuine positive squarefree-sum seed A of size k, with minimum-density residue cardinalities at every prime <=v, and some integer X>=M=max A such that the prefix survivor count satisfies
    S_v(X,H) <= H Pi_v [1-(2/pi) pi^(-t)].
Here Pi_v is the product of the local legal densities, including 1/4 at 2. The seed and phase may depend on H and v. There is no upper bound asserted on M, and X need not equal M.

**Proof.** At p in B write q=p^2, h=(q-1)/2, b_p=(Q/q)^(-1) mod q. Prescribe R_p={r mod q: b_p r mod q in {1,...,h}}. This is nonzero, opposite-free, and saturated, with h<=k, hence its legal-extension set equals R_p. At every odd p<=v outside B choose any nonzero opposite-free set of size min(k,(p^2-1)/2); at 2 use the seed class 1 mod 4. Realize the profiles by the finite-profile realization lemma in the pinned referee audit. Every local density is minimal by cardinality.

Let a be the prefix indicator of period T=4 product_{3<=p<=v} p^2. At frequency 1/Q its Fourier coefficient factors by CRT. All primes outside B contribute their density because Q divides T and is coprime to those local moduli. At p in B the magnitude is cos(pi/(2q))/(q sin(pi/q))>=1/(2pi), since q>=9. Its local density is h/q<1/2, so
    |ahat(1/Q)| >= Pi_v pi^(-t).
For D_H(X)=sum_{j=1}^H a(X+j)-H Pi_v, the Fourier coefficient at this frequency is ahat times the geometric sum, whose magnitude is sin(pi H/Q)/sin(pi/Q)>=2H/pi since H<=Q/2. The mean of D_H is zero. If d=-min D_H, then D_H+d is nonnegative with mean d, so any nontrivial Fourier coefficient has magnitude <=d. This proves the inequality for some phase X, which can be translated by T until X>=M. QED.

**Consequence at the target scale.** For any fixed C>0 and all sufficiently large k, every integer 1<=H<=exp(C sqrt(k)/log(k+2)) falls in the allowed range. Then t=O_C(1+sqrt(k)/log^2(k+2)), so the relative negative discrepancy forced by the lemma is at least
    exp(-O_C(sqrt(k)/log^2(k+2))).
But the product Pi_v is at most (1/2)^N = exp(-Omega(sqrt(k)/log(k+2))) since every prime in C_k is saturated. Hence even a length-dependent lower bound
    S_v(X,H) >= H Pi_v (1-O(Pi_v))
is false uniformly on this target window scale. The O constant is fixed, and v can be the original polynomial cutoff, or a much larger finite cutoff. The ratio between the certified deficit and Pi_v tends to infinity. This strengthens the prior long-window additive obstruction: the relative accuracy needed to obtain an upper count by summing first-failure lower bounds is not available in the worst case even at the actual target length. It does not rule out a lower count with any fixed fraction of the density, nor a bound whose start is specifically M or whose admissible H depends on M. It is an actual discrepancy, not a coefficient rounding budget.

## 2. Cofactor-switch tail count

Let N>=0, H>=1 be integers and V>=1 real. Write Y=N+H. Count pairs (d,m) of positive integers with d>V and N<d^2 m<=Y. For each m<=Y/V^2, the admissible d belong to an interval of length (sqrt(Y)-sqrt(N))/sqrt(m). The count is at most its length plus one. Since sum_{m<=B} m^(-1/2)<=2 sqrt(B) for real B>=0 (empty sum allowed),
    #{(d,m)} <= Y/V^2 + 2 sqrt(Y)(sqrt(Y)-sqrt(N))/V
              <= Y/V^2 + 2H/V.
This upper bounds the number of integers in the interval divisible by some prime square p^2 with p>V. It is valid even when H>N, and uses no prime-distribution or seed-profile hypothesis. Multiple representations only overcount. For the ordinary extension sieve apply to x and each x+a (a in A) at odd primes, and for the saturation sieve also x-a, with nonnegative interval starts as X>=M. Each such shift has Y<=2X+H. Thus at most K((2X+H)/V^2+2H/V) candidates fail at primes >V, with K=k+1 or K=2k+1 respectively. This bound deliberately ignores any existing CRT class.

## 3. Combine with density-adaptive conditioning, retaining W and R

Use the setup of the tail lemma from AFFINE-TAIL-REDUCTION: fixed CRT class mod W, medium primes through w>=4K, product Pi, D=W/Pi, candidate count at least (7/8) H/D-E, and conditioned upper counts at most (9/8) H/(D ell^2)+U for tail primes ell in (w,L]. Assume ell>w coprime to W and all tail violations are among at most K shifts x, x+a, or x-a, with nonnegative starts and endpoints <=2X+H. Take
    L=max(w,ceil(16K/Pi)),
    V=ceil(max(W L,(2X+H)^(1/3))).
For w<ell<=L conditioned summation costs at most (9/32) H/D + K U L (as before). For L<ell<=V use the CRT count for each of <=K forbidden residues, ignoring medium constraints, costing at most
    K H/(W L) + K V <= H/(16 D) + K V.
For ell>V use the cofactor lemma, costing at most
    K(2X+H)/V^2 + 2 K H/V <= K V + H/(8 D),
since V>=WL>=16KD and V^3>=2X+H.
The legal count is therefore at least
    (13/32) H/D - E - K U L - 2 K V.
As V<=WL+(2X)^(1/3)+H^(1/3)+1, it is positive for integer H satisfying
    H >= 8D[E+K U L+2K(WL+1)]
         +24 D K X^(1/3)+(16 D K)^(3/2).
Indeed each of the three error groups is then <=H/(8D), leaving H/(32D)>0. No cutoff depending on an unknown solution is needed: V is computed from the chosen H.

For Theorem G use w=4K and E=U=R. Since L=ceil(16K/Pi), this gives
    H=O(W R K^2/Pi^2 + W^2 K^2/Pi^2 + W K X^(1/3)/Pi).
The lower term D R, the ceiling terms and the (DK)^(3/2) term are absorbed as D>=1, K>=1, Pi<=1, R>=1. At X=M we obtain unconditionally
    L(A)-M <= exp(O(sqrt(k))) (1+M^(1/3)).
The analogous improvement holds for quantitative saturation. Relative to the previous density-adaptive tail result, the exponent on the seed maximum improves from 1/2 to 1/3, while the explicit linear R dependence and other parameter dependence are preserved. This does not change the worst-case k-exponent. The cofactor count itself is elementary and no novelty claim is made.

## 4. Implication for the surviving fixed-fraction input

Let d=d_k be the minimum full legal-extension density from the previous notes, log(1/d)=O(sqrt(k)/log(k+2)). Take L=ceil(24K/d), and suppose one can establish a prefix count through L of at least d H/2 for all genuine seeds and X>=M, at all integer H>=B(k)=exp(O(sqrt(k)/log(k+2)). This is an unproved hypothesis, not implied by the previous sections. The same conclusion follows if the count is established just at the chosen H.

Here W=1 and we require no conditioned upper estimate. Take V=ceil(max(L,(2X+H)^(1/3))). The raw union bound over L<ell<=V costs at most KH/L+KV, and the cofactor bound for ell>V costs at most 2KH/V+KV. Total tail loss is at most
    d H/8+2KV.
Thus legal count is at least 3d H/8-2K(L+1+(2X)^(1/3)+H^(1/3)).
For integer H>=B(k) satisfying
    H >= 16 K(L+1)/d + 24 K X^(1/3)/d + (16 K/d)^(3/2)
each of the three error groups is <=d H/8 (the middle one is strictly smaller for X>0), so a legal point exists. All parameters except X are on the target exponential scale. Conditional conclusion:
    L(A)-M <= exp(O(sqrt(k)/log(k+2))) (1+M^(1/3)).
This improves the earlier sufficient reduction's theta=1/2 to theta=1/3 without requiring a better input on the small/medium primes. The unresolved fixed-fraction lower estimate is unchanged.

## 5. Computation and limits

The previous finite replay was independently checked in a local Python execution using the same residue and sliding-window logic: W=44100, H=22050, minimizing phase 12445, count 340, density prediction 576, deficit 236; the covering instance k=3,L=31 uses primes 17,19,23,29,31 and covers 15 integers. No numerical evidence is used for the new proofs. The new symbolic Fourier family has no finite witness requirement; a finite profile does not certify a bound on the realizing seed maximum.

The promising remaining target is a fixed-fraction lower count at an interval scale that may depend on M. A global additive theorem and the high-accuracy relative version at the target scale are both obstructed, while a fixed-fraction theorem is not. The tail has now been reduced to a cofactor count that tolerates a smaller M exponent. No Lean changes, no upstream PR.
