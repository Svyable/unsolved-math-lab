# Survivor-adaptive covering at the actual seed maximum

**Status:** written proof, self-checked; not Lean-verified or independently refereed. No solution or priority claim. Continues [ACTUAL-DISCREPANCY-OBSTRUCTION.md](ACTUAL-DISCREPANCY-OBSTRUCTION.md) and [LOCAL-RESONANCE-COFACTOR-TAIL.md](LOCAL-RESONANCE-COFACTOR-TAIL.md). This strengthens the covering obstruction to the actual seed start, with quantitative control of the realizing maximum. It does not disprove a fixed-fraction lower count at a sufficiently large exponential threshold, or the M-dependent target gap.

## 1. Definitions and statement

For odd primes p let h_p=(p^2-1)/2. A compatible seed profile R_p is nonempty, excludes zero, has no opposite pair, and has cardinality at most k. The legal residues are the complement of {0} union (-R_p). At 2 use the common class 1 mod 4. Write
    d_j(v)=(1/4) product_{3<=p<=v} (1-(1+min(j,h_p))/p^2)
and let d_j be the infinite product.

Fix integers k>=2 and L>8(k+1). Set K=k+1, m=#{primes L/2<p<=L}, d=d_{k-1}(L/2), and
    H=min(floor((k-1)m/d), floor(L^2/16)-1).
Assume m>=1 (true by Bertrand's postulate for these L). Then there exists a k-element positive squarefree-sum seed A, with M=max A, such that every x in (M,M+H] fails the legal-extension test at some prime <=L. Moreover the finite profiles can all have maximal cardinalities min(k,h_p), and
    product_{L/2<p<=L} p^2 + 1 <= M <= 128 K^2 k^2 T^2,
    T=4 product_{3<=p<=L} p^2.
In particular log M=Theta(L) as L tends to infinity under the hypotheses, by PNT, uniformly in k<=L/8.

## 2. A periodic legal-start counting lemma

Let S be a nonempty periodic subset of Z with period Q and density d. For any integer H>=1 there exists X in S with at most ceil(dH) members of S in (X,X+H].

Proof: write the bi-infinite increasing enumeration s_i, with s_{i+q}=s_i+Q where q=dQ. Put r=ceil(dH). The mean of s_{i+r}-s_i over q consecutive indices i is r Q/q=r/d>=H, by summing r successive gaps (also valid if r>q). Thus some i has s_{i+r}-s_i>=H. Starting at X=s_i the interval contains at most r points, since if the distance is exactly H its last possible member is s_{i+r}. QED.

This guarantees a sparse window beginning at a legal residue, not an arbitrary phase.

## 3. Spend tail primes only on survivors

At every odd prime <=L/2 choose an arbitrary compatible profile of cardinality min(k-1,h_p), and use class 1 mod 4. Let S be the resulting periodic legal pattern of density d. By section 2 choose X0 in S with at most ceil(dH)<=(k-1)m survivors at offsets J={j in [1,H]:X0+j in S}.

For every odd p<=L/2, add X0 mod p^2 to R_p if it is not already present. This is compatible because X0 is legal: it is nonzero and its negative was not in R_p. The cardinality is at most k and at most h_p. Pad to min(k,h_p) by adding unused opposite-pair representatives if necessary. Adding seed residues only shrinks the legal pattern, and the intended maximum's phase remains legal and now actually belongs to each seed profile. This k-1 to k step is essential: a legal phase need not belong to an unsaturated seed profile.

Partition the original offsets J among the m tail primes in blocks J_p of size at most k-1, with empty blocks permitted. At each tail prime prescribe the intended maximum M to be 1 mod p^2 and set
    R_p={1} union {-1-j mod p^2:j in J_p}.
Since 2(H+1)<(L/2)^2<p^2, the negative residues are distinct, nonzero, and no two are opposite. None is opposite to 1 because j>=1, and none equals 1. The cardinality is <=k, and h_p>=k under the hypotheses; pad to k with unused opposite-pair representatives. Each j in J_p will fail at p because M+j is opposite a seed residue.

By CRT, prescribe the final seed row to be X0 mod every small-prime modulus (including mod 4) and 1 mod every tail-prime square. It lies in all the prescribed seed profiles. Make k rows surjective in each prime column and reserve this tuple for the final row; this is possible since every profile has size <=k.

Any realization of these rows as an increasing squarefree-sum seed A has the claimed gap: an offset not in J failed the original small-prime pattern and still fails after padding, while every offset in J fails at its assigned tail prime. This proof requires no independence assumption.

## 4. Quantitative realization

The following direct estimate is also a quantitative version of the finite-profile realization argument in the pinned [referee audit](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md).

Each of the k rows is a single CRT class mod T. Let B=128 K^2 T^2 k, an integer. Realize rows in order, choosing the next integer x in (X,X+B], where X is the previous maximum (X=0 initially). At specified primes all sums, including the diagonal, already pass. Outside primes p>L, there are at most K forbidden residues, and p is coprime to T. Each contributes <=B/(Tp^2)+1 per forbidden class. At stage i<=k all x and previous a are <=kB, so every offending prime is <=sqrt(2kB). The legal count in the CRT class is at least
    B/T - 1 - (KB/T) sum_{p>L} p^-2 - K sqrt(2kB)
    >= (5/8) B/T - 1 > 0.
Here K/L<1/4 and K sqrt(2kB)=B/(8T). Choose a legal integer, then continue. This gives M<=kB. Also M>1 and M=1 mod every tail-prime square, so M>=product_tail p^2+1. PNT yields the claimed logarithmic scale. No M bound is hidden in the gap construction.

## 5. Consequence for the fixed-fraction input

The proposed fixed-fraction hypothesis in LOCAL-RESONANCE-COFACTOR-TAIL uses L=ceil(24K/d_k), a cutoff on the target exponential scale. For this choice, d=d_{k-1}(L/2)=Theta(d_k). Indeed changing k to k-1 changes each odd-prime local density by at most 1/p^2, whose relative cost is at most 3/p^2; the product of these relative costs is bounded. Omitting the tail above L/2 changes the density by a factor exp(O(K/L)), using the bound 2K sum_{p>L/2} p^-2=O(K/L) for sufficiently large k. Thus the ratio is bounded independently of k.

By PNT m=Theta(L/log L), so the first argument of the minimum defining H is Theta(k L/(d_k log L))=Theta(L^2/log L). The L^2/16 cap is eventually inactive. Consequently
    H=Theta(k^2/(d_k^2 log L)).
Any M-independent threshold B(k) for a positive fixed-fraction count through L at *every* integer H>=B(k), even only at the actual maximum of each seed, must exceed this H for sufficiently large k. In logarithmic terms the necessary scale is
    log B(k) >= 2 log(1/d_k) + 2 log k - log log L - O(1).
The prior cover-all-integers argument only forced H=Omega(kL/log L); covering survivors gains a factor 1/d_k. The result remains consistent with B(k)=exp(O(sqrt(k)/log(k+2))) with a sufficiently large constant.

## 6. Where the M-sensitive target is genuinely open

The preceding cofactor-tail note established an unconditional bound
    gap(A) <= exp(C sqrt(k))(1+M^(1/3))
for some absolute C. For any fixed theta in (1/3,1), if
    log M >= C sqrt(k)/(theta-1/3),
then gap(A)<=2 M^theta. Thus to prove the requested target with, for example, theta=2/3, it suffices to handle seeds with log M<3C sqrt(k). This is a rigorous restriction of the remaining regime, not an estimate in that regime.

Our new adversarial seeds at L=ceil(24K/d_k) have log M=Theta(L), exponentially larger than sqrt(k). The gap H=Theta(L^2/log L)=Theta((log M)^2/log log M) is dwarfed by any fixed positive power of M. The construction cannot refute the M-sensitive target. Its deliberate common maximum phase M=1 at every tail prime is itself too expensive for the hard regime: if M>1 and p^2 divides M-1 at m primes p>L/2, then m<=log M/(2 log(L/2)), whereas this construction uses Theta(L/log L) primes. This observation only excludes this particular common-phase realization mechanism; it is not a lower bound on M for arbitrary coverings.

The open task is to exploit the actual height restriction log M=O(sqrt(k)), or prove fixed-fraction counts at longer target-scale windows. Arbitrary compatible finite profiles with uncontrolled realizing heights need not be a useful model in the hard regime.

## 7. Exact finite replay

The accompanying replay constructs and verifies a k=2,L=17 instance, with original density 1081/6300 and H=17. The genuine seed is
    A={116459709977,260620460101}.
The two original small-sieve survivors in offsets 1..17 are 4 and 12, covered by prime squares 11^2 and 13^2. The maximum is 1 modulo the full period T=260620460100. The actual first legal next term is M+20=260620460121. The replay uses only the Python standard library, exact CRT and trial division; no heuristic or numerical estimate is used in the theorem.

No Lean changes, upstream PR or solution claim.
