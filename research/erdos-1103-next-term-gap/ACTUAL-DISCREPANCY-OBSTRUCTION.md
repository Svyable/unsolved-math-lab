# Actual discrepancy and the failure of the lower-only additive target

**Status:** written proof, self-checked, not Lean-verified or independently refereed. No solution or priority claim. Follow-up to [AFFINE-TAIL-REDUCTION.md](AFFINE-TAIL-REDUCTION.md) and [BOOLEAN-SIEVE-BARRIER.md](BOOLEAN-SIEVE-BARRIER.md). The additive hypothesis in the former is false; its conditional implication and unconditional tail lemma remain valid. The finite-profile realization in the pinned [referee audit](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md) is used in both constructions.

## 1. Actual Fourier discrepancy at the full cutoff

Let k tend to infinity, K=k+1, z=floor(sqrt(2k+1)), w=4K. Put
    W=4 product_{3<=p<=z} p^2,
    T=4 product_{3<=p<=w} p^2,
    n=#{odd primes <=z}.
Then W divides T. At 2 let the allowed residue be 1 mod 4. For each odd p<=z put q=p^2, h=(q-1)/2<=k, and let b_p be the inverse of W/q mod q. Choose the seed profile
    R_p={r mod q: b_p r mod q belongs to {1,...,h}}.
This set has cardinality h, contains no zero or opposite pair, and is saturated. Its legal-extension set is exactly R_p. At all odd primes z<p<=w choose any nonzero opposite-free R_p of size k (possible since p^2>2k+1); hence the full profile minimizes each local legal density. The audit realizes this finite profile on a genuine k-element seed A. No upper bound on M=max A is asserted.

Let a(x) be the indicator of the legal residue pattern at all p<=w, a T-periodic function with mean Pi. Use e(t)=exp(2 pi i t). Define
    ahat=(1/T) sum_{x mod T} a(x)e(-x/W).
By CRT and W|T the character factors across p<=z; the p>z factors are just their local densities. At p=2 its magnitude factor is 1/4. At odd p<=z the factor is
    (1/q) sum_{j=1}^h e(-j/q),
whose magnitude is cos(pi/(2q))/(q sin(pi/q)) >= 1/(2 pi), using q>=9 and sin u<=u. Consequently
    |ahat| >= (1/4)(2 pi)^(-n) Pi_out,
where Pi_out=product_{z<p<=w}(1-K/p^2). For all sufficiently large k these probabilities are at least 1/2 (indeed the next integer square above 2k+1 is >=2k+2). By prime counting and partial summation log(1/Pi_out)=O(sqrt(k)/log(k+2))=O(n). Also Pi=(1/4) Pi_out product_{p<=z, p odd} h/p^2, giving |ahat| >= Pi pi^(-n).

For an integer H>=1 define D_H(X)=sum_{j=1}^H a(X+j)-H Pi. This is real, periodic, and mean zero. The Fourier coefficient at frequency 1/W is
    Dhat=ahat sum_{j=1}^H e(j/W).
If D_H(X)>=-E for all phases X, then D_H+E>=0, and its coefficient at this nontrivial frequency has magnitude at most its mean E, by the triangle inequality. Equivalently there exists a phase X with
    D_H(X) <= -|ahat| |sum_{j=1}^H e(j/W)|.
For 1<=H<=W/2, the geometric sum has magnitude sin(pi H/W)/sin(pi/W) >= 2H/pi. In particular H=W/2 is an integer and the magnitude is 1/sin(pi/W)>=W/pi. Therefore
    min_X D_{W/2}(X) <= -W/(4 pi) (2 pi)^(-n) Pi_out.
PNT gives log W=Theta(sqrt(k)) and n=Theta(sqrt(k)/log(k+2)), so this is a negative actual discrepancy of magnitude exp(Omega(sqrt(k))). The phase X can be translated by a multiple of T to make X>=M without changing the count. This does not assert that X=M, or control M.

This disproves the lower-only uniform additive hypothesis (L) in AFFINE-TAIL-REDUCTION even for the full prefix w and actual seeds, even when starts are restricted to X>=M. It is not a lower bound on a rounding budget: it is a lower bound on a real negative counting discrepancy. It also rules out a general additive estimate at any H<=W/2 for which H exp(-O(n)) exceeds the proposed error. More precisely for every such H the same profiles satisfy
    min_X D_H(X) <= -(2/pi) H Pi pi^(-n).
The relative deficit certified by this argument is exponentially small in n, so it does NOT rule out a fixed-fraction lower count at a suitable scale, nor the next-term gap. No numerical witness is required for this symbolic family.

## 2. Why a maximum-gap-only bypass at an enlarged cutoff is circular

For integer L and k>=1 let m=#{primes L/2<p<=L}. Suppose L/2>2 and 2km<(L/2)^2. Put H=km. Partition {1,...,H} into m consecutive blocks of k integers, one block B_p for each such prime. Define R_p={-j mod p^2:j in B_p}. Since 2H<p^2, these are k distinct nonzero residues with no opposite pair. Thus every j in B_p fails the p test. Choose any compatible profiles at all other primes <=L, including 1 mod 4. The audit realizes these profiles on a genuine seed of size k. The full prefix sieve has a completely empty interval (0,H], and by periodicity an empty interval of length H starting at some X>=M.

For L sufficiently large relative to k (e.g. L>8k suffices by m<=L), the hypotheses hold. By PNT, H=Theta(k L/log L). Therefore any uniform maximum-gap parameter G for compatible profiles up to L (every integer interval of length G has a hit) must exceed H. A proposed argument using only one survivor per G integers and the raw union bound above L needs K/L << 1/G, e.g. L>=4KG. But for L=exp(O(sqrt(k)/log(k+2))) with L>8k and k large, k L/log L is much larger than L/(4K), since kK/log L tends to infinity. So no such self-consistent G exists in that regime. This is not a counterexample to a gap bound with an independent, sufficiently larger H scale, or to a bound depending on the seed maximum. It only defeats the max-gap + unconditioned tail-union strategy that requires L>=4KG.

The construction is symbolic, with exact hypotheses, rather than an experimental witness. The accompanying replay checks a finite instance of the local-profile construction and the Fourier formula; it is not evidence for the asymptotic conclusion.

## 3. A surviving, weaker sufficient hypothesis: scale-local relative lower count

Let
    d_k=(1/4) product_{p odd}(1-(1+min(k,(p^2-1)/2))/p^2),
the exact minimum limiting density from the existing work. It is positive and log(1/d_k)=O(sqrt(k)/log(k+2)), by splitting at sqrt(2K) and using Chebyshev/partial summation. Let L=ceil(8K/d_k). In particular L is exp(O(sqrt(k)/log(k+2))) and L>=8K.

A sufficient input is the following, for some B(k)=exp(O(sqrt(k)/log(k+2))): for each genuine k-seed and every X>=M, at every integer length H>=B(k) (or simply at the chosen H below), the prefix count through L obeys
    S_L(X,H)>= (d_k/2) H.
One may instead assume this for every compatible finite profile, which is stronger than necessary. It is a fixed-fraction lower count, not additive discrepancy, and no conditioned estimate is assumed. It is important that H can be much larger than L: the covering construction shows that at H=Theta(k L/log L) uniform lower counts can fail.

For all remaining primes ell>L, each of <=K forbidden classes contributes at most H/ell^2+1, and ell<=sqrt(2(X+H)). The total loss is at most
    KH/L + K sqrt(2X) + K sqrt(2H)
    <= d_k H/8 + K sqrt(2X) + K sqrt(2H).
Take integer H>=max(B(k), 16K sqrt(X)/d_k, 128 K^2/d_k^2). Then both square-root terms are <=d_k H/8, leaving at least d_k H/8>0 legal points. At X=M this gives the desired gap with theta=1/2. All parameters have target exponential scale, including L and B, if the hypothesis is proved.

Tradeoff: this avoids BOTH the false global additive-discrepancy input and the separate conditioned upper estimate, at the cost of enlarging the sieve cutoff from polynomial w to L and asking for a relative lower count at a suitable (potentially larger) window length. The new hypothesis is NOT proved here and the Fourier and covering constructions above do not disprove it. One can take B at least 8 k L/d_k, still on the target exponential scale, to avoid the explicit covering example. This is a legitimate but not necessarily easier analytic target; no claim is made that it is equivalent to the original polynomial-cutoff conditional problem.

## 4. What to attack next

Do not attempt to prove uniform additive error independent of H, even by clever cancellation: actual resonant profiles forbid it. Do not try to derive a cutoff self-consistency condition from maximal gaps alone. A meaningful next experiment/theorem is a fixed-fraction lower count for H=exp(C sqrt(k)/log(k+2)) at a cutoff L with a smaller exponent constant, preferably exploiting the constraint that the actual seed has M comparable to the interval start. For the original cutoff, relative, length-dependent conditioned estimates remain a separate viable route. The Fourier obstruction gives exponentially small relative deficits, not constant relative deficits. Neither route is established here.
