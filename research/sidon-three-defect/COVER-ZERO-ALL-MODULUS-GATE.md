# Exact cover audit and all-modulus missing-moment gate

2026-12-10. Written conditional implications and exact integer replay. No new Sidon upper bound, no Lean certification, no claim of priority. Target unchanged: one fixed epsilon>0 below 2sqrt(2)/3, uniformly in N and actual Sidon sets. The D-gap and inverse completeness both remain required.

Sources: PR #29 at 4fa8a61353046a0e2193ea12edf53eaea8baeaf9, `middle_multiscale.py` lines 150–165 (actual hole-count implementation); PR #38 at d3814c1b4736ba84490a3a260f0a5e7192706eed, SHORT-BAND-OWNERSHIP-LEDGER.md and RENORMALIZED-DIFFERENCE-DEFECT.md; PR #65 at b2d631f32b1087e65193b0f38c4883e463ba3191; the erdos-30 exact tent note on research/fang-exact-tent-gap-dec10. The inverse statements cited here are written conditional research results, not assumptions that a saturating sequence exists.

## 1. Exact live predicate and replay

For the three disjoint ordered components L,B,R the live code computes, at input h, H=floor(h/2),

    strict(H) = |[1,H] minus (Delta(L) union Delta(B) union Delta(R))|,
    global(H) = |[1,H] minus Delta(A)|.

This is the cover statistic, not the complete Sidon validator. The source jackhammer separately checks full Sidon uniqueness, which rejects all non-Sidon fixtures. Replayed the same predicate in cover-zero-exact-replay.cjs, with no floating-point decisions.

* Fang m=2, split first/last marks, h=2: 100 outcomes, 66 non-Sidon, 16 strict-zero, 14 both non-Sidon and strict-zero.
* Prior owner-path fixture A=(0,1,15,19,22,28,43,54,56), split 2/5/2: strict=global=0 at h=8 (H=4), internal differences distinct, but repeated positive distances 13,15,21,28.
* PR #65 fixture A=(2,10,12,35,37,38,42,45,51), split 2/5/2: strict=global=0 through h=16 (H=8), internal differences distinct, but eight repeated positive distances. At h=18 strict=1 and global=0 (distance 9 has a cross owner).
* All subsets of [0,N-1] for N=1..12, all contiguous three-component partitions and H=0..N-1: 2,396,160 cases, including 146,488 genuine Sidon partition-window cases; exact strict-global identity passes on all genuine cases. 832,978 non-Sidon partition-window cases with H>0 have strict=0 (not a count of distinct sets).

This settles the missing *finite diagnostic* in the previous audit, not full asymptotic profile realizability. Neither fixture passes the independent global Sidon validator or has a demonstrated asymptotic profile. Zero strict cover is not sufficient to infer Sidon uniqueness.

## 2. Conditional microscopic obstruction is reversed

For actual Sidon A, difference injection gives the exact identity

    strict(H) = global(H) + cross(H),

where cross(H) counts all unordered pairs in different components whose positive distance is at most H. This is not valid for arbitrary non-Sidon A with cross counted by multiplicity.

Suppose A_N is a sequence attaining the Umaru coefficient, and assume the written boundary inverse and short-band global occupation conclusions of PR #38. Put M=floor(sqrt(2)N^(3/4)). Take the two microscopic atom clusters of width w_N=o(M), each of size (1/sqrt(2)+o(1)) N^(1/4), and B the remaining marks. In the normalized boundary measure of B there is no atom at zero.

For ANY H_N=o(M), any cross pair between an endpoint cluster and B at distance <=H_N uses a B mark within distance w_N+H_N of that physical end. There are o(N^(1/4)) such B marks: for every fixed eta>0 eventually the shrinking interval is contained in the eta M interval; use vague convergence, then eta down to zero and the atom-free limit. The endpoint cluster has O(N^(1/4)) marks, so their product is o(sqrt(N)). Pairs joining the two far ends have length (1-o(1))N and cannot be short. Thus cross(H_N)=o(sqrt(N)). The global holes count is o(sqrt(N)) by monotonicity from the fixed bM occupation law for any fixed 0<b<1. Consequently

    strict(H_N)=o(sqrt(N)).

This is conditional on the saturation inverse, not an actual constructed sequence. It reverses the heuristic Theta(sqrt(N)) cross claim at shrinking scales in PR #29. An empty moat is not necessary: o(N^(1/4)) nearby retained marks suffice. On the other hand for fixed 0<b<1 the short-band ledger already proves

    strict(floor(bM))/sqrt(N) -> U(b)-1 = exp(b)-1.

The scale distinction is essential. For a fixed transition-scale window the strict cover pays for realized cross distances. They are NOT missing globally. A triangular weighted version of this exact distinction is

    N^(1/4) sum_(strict holes) (1-d/M)_+/M
      - N^(1/4) sum_(global holes) (1-d/M)_+/M
         -> (e-2)/sqrt(2).

Indeed the difference is the sum over cross-owned distances, and the normalized cross-distance measure tends to exp(t)dt on [0,1) by the short-band law; convergence on the full compact interval follows from the endpoint squeeze at 1, where U is continuous, or truncation with the vanishing triangular weight and bounded cross count at t<=1. The mass at zero is zero after removing the microscopic clusters. Integrate (1-t)exp(t), use N^(3/4)/M -> 1/sqrt(2). No global D-gap follows from this positive strict-vs-global difference.

## 3. New uniform-in-modulus missing-moment lower bound

Let k=|A|, m=floor(k/2), h_1<...<h_m be the first m positive integers with q h_i not in Delta(A), and define F_q=q^3 sum h_i^2/N^2 (the Fang moment normalization, not our D). For any positive integer q and any real cutoff bM>0 define r_b=global(floor(bM)). At most r_b of those m missing multiples have q h_i<=bM, because distinct indices give distinct actual missing distances. Thus, with no asymptotic premise,

    F_q >= q (bM)^2/N^2 * max(0,m-r_b).       (1)

In particular, for a hypothetical ceiling sequence with k/sqrt(N)->1 and the written short-band inverse conclusion r_b=o(sqrt(N)) for every fixed 0<b<1, (1) gives

    liminf_(N->infty) inf_(q>=1) F_q/q >= b^2.

Let b increase to 1 to conclude

    liminf_(N->infty) inf_(q>=1) F_q/q >= 1.    (2)

Uniformity over ALL positive moduli is literal: the RHS of (1) after dividing by q is independent of q. No equidistribution among residue classes is assumed. This is a conditional lower bound, not a contradiction. It is far stronger than simply checking the q=1 integral. It also shows that searching for the bounded-modulus tent sufficient condition F_q<=1/12+1/(400Q) (q<=Q) on a genuine inverse-profile sequence cannot succeed unless another argument first excludes the profile or the purported inverse is wrong.

## 4. Direct quantitative bridge from small Fang moment to genuine global holes

Rearrange (1), without a saturation inverse:

    r_b >= m - F_q N^2/(q b^2 M^2).         (3)

For k/sqrt(N)->1, b=1/2, M~sqrt(2)N^(3/4), q>=1, and F_q<=1/12+1/400=103/1200, this gives uniformly

    liminf r_(1/2)/sqrt(N) >= 1/2 - 2*(103/1200) = 197/600 > 3/10.

In the genuine triangular defect normalization of PR #29 the globally missing distances d<=M/2 each have weight >=1/(2M). Hence

    liminf N^(1/4) sum_(global missing d) (1-d/M)_+/M
        >= 197/(1200 sqrt(2)) > 3/(20 sqrt(2)).

For Umaru's actual unnormalized cubic energy weight W_M(d)=(4M/3)(1-d/M)^2(2+d/M), the same cutoff has W_M(d)>=5M/6. Thus the global missing-weight energy normalized by N^(5/4) has liminf >= (5 sqrt(2)/6)*(197/600)>0. No substitution of strict holes for global holes. This is an explicit connection from a small Fang moment to a real D-gap in these normalizations; it does not show that such a modulus exists. It does not prove the exact HZ vector adapter.

## 5. Disposition and next arithmetic target

The finite cover diagnostic is now tested against the actual PR #29 implementation, and cannot serve as a standalone separator. The shrinking-scale heuristic is inconsistent with the written inverse conclusions, while the fixed-scale strict-hole charge is accounted for by cross ownership. The all-modulus lower bound shows why the moment route is a sufficient but not independently forced gap criterion. No new uniform coefficient.

Concentrate on actual arithmetic incompatibility between the two translate packings and the prescribed global missing-distance law. The certified owner-path rules already show equal voltage forces equal endpoints but leave disjoint matchings untouched. A next exact lemma must exclude that sparse matching regime under global difference uniqueness plus the inverse profile, or force a quantitatively excessive global missing weight/occupancy variance. Do not count the strict-hole budget as such a penalty and do not infer a bad window from unquantified o-errors. Preserve the inverse-completeness gate.

Replay: node research/sidon-three-defect/cover-zero-exact-replay.cjs. Observed exact integer checks in authoring JS runtime; no Lean run or independent replay of the conditional analysis.
