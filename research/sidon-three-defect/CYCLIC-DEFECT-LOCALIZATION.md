# Endpoint concentration forces macroscopic cyclic difference defects

Written proofs and exact finite replay, not Lean-certified, independently refereed, or a new Erdos #30 bound. Follow-up to PR #33 at 31413c375f50f70d270c130bf5bc3ba5f0a6f0b3 and the maintainer's translation counterexample. The saturation results below are conditional on the existing written boundary-renewal and bulk-cluster theorems; they do not assert existence of a saturating sequence.

## 1. Counterexample and intrinsic defect ledger

Let v=m(m-1)+1 and D a perfect cyclic difference set of m marks. Every nonzero translate D+t intersects D in exactly one mark, by uniqueness of the representation of t as a directed difference. The translate is still perfect modulo v and is Sidon when lifted to [0,v-1]. For 1<=d<=(v-1)/2, its unique shorter arc crosses the fixed cut for exactly d of the v translations. Hence if L_t(h) counts missing integer distances in [1,h], then

    sum_t L_t(h) = h(h+1)/2.

For h=floor(Cm), fixed C and sufficiently large m, the average over NONZERO t is at most h(h+1)/(2(v-1))=O_C(1). A nonzero t attains this bound and it applies simultaneously to all smaller scales by monotonicity. Thus nearly complete replacement with bounded short losses is possible. This refutes the proposed unrestricted deletion-to-holes implication in the previous PR33 note's next-target paragraph, not the proved endpoint-specific insertion barrier. These translations do not realize the two-strip concentration.

For any integer Sidon B in [0,v-1] (v odd, not necessarily perfect), set D_B equal to its positive integer differences and r(d)=1_{d in D_B}+1_{v-d in D_B} for 1<=d<=(v-1)/2. Write P(h), Z(h) for the counts of r=2 and r=0 respectively up to h; L(h) for absent positive integer distances up to h; C(h) for present distances in [v-h,v-1]. Then, exactly,

    P(h)-Z(h)=C(h)-L(h),   Z(h)<=L(h),
    C(h)-L(h)<=P(h)<=C(h).

At h=(v-1)/2 the global balance is Z-P=(v-1)/2-binomial(|B|,2). If |B|=m and v=m(m-1)+1 then P=Z. Both are invariant under cyclic translations, irrespective of the linear cut, whenever the readout is Sidon.

For cyclic H-window counts X_c and k=|B|, the exact variance for 1<=H<=(v+1)/2 is

    sum_c (X_c-kH/v)^2
      = (k-1)H + (1-k^2/v)H^2
        + 2 sum_{d=1}^{H-1} (H-d)(r(d)-1).

This follows by counting ordered pairs of window positions: directed difference d occurs r(d) times, and v-d the same. The simpler baseline (m-1)H(1-H/v) is exact ONLY when k=m and v=m(m-1)+1. In particular, under the maintainer's hypotheses s=o(m^(3/2)), ell>=(sqrt(2)-o(1))sqrt(m), choose max(s,m)=o(H), H=o(m^(3/2)). At least H-s+1 windows contain the ell marks; their variance is at least (2-o(1))mH. The baseline is (1+o(1))mH, so P>=(1/2-o(1))m. For k=m also Z=P. The same positive-defect conclusion holds for k=m+O(sqrt(m)) by the general variance formula, but equality Z=P does not.

## 2. Direct finite endpoint-defect tradeoff (stronger localization of positive defects)

Let E_L,E_R be subsets of B contained respectively in [0,s_L] and [v-1-s_R,v-1]. If h>=s_L+s_R+1 and h<=(v-1)/2, their |E_L||E_R| cross differences are distinct, all in [v-h,v-1]. Consequently

    P(h)+L(h) >= C(h) >= |E_L||E_R|.

If |E_L|,|E_R|=(1/sqrt(2)+o(1))sqrt(m), at least (1/2-o(1))m positive cyclic defects OR missing short integer differences must occur, already at any scale covering the seam. For k=m, this also implies Z+L(h)>=(1/2-o(1))m. It excludes the whole intrinsic near-perfect cyclic lane (P=o(m)) if short coverage is required, without any choice of reference Singer core. The same conclusion holds if the endpoint neighborhood is any single cyclic interval of length s and ell~sqrt(2m), via the variance argument in section 1. The finite direct product inequality is specialized to two opposite linear endpoints.

## 3. Conditional inverse saturation: positive defects localize, negative defects escape

Assume a hypothetical saturating sequence A in [0,v-1], v=m(m-1)+1, m -> infinity, with

    k=|A|=sqrt(v)+(gamma+o(1))v^(1/4),
    gamma=2sqrt(2)/3.

The boundary-renewal theorem supplies disjoint endpoint clusters E_L,E_R with |E_L|,|E_R|=(1/sqrt(2)+o(1))sqrt(m) and width s=o(m^(3/2)); denote the remaining middle by M_A. Equivalently assume these cluster counts and k=m+O(sqrt(m)); the following scale-local result uses only those hypotheses and the bulk-cluster theorem. Call h admissible if max(s,m)=o(h) and h=o(m^(3/2)).

The bulk-cluster equality theorem (BULK-CLUSTER-BUDGET.md), applied at window 4h, implies:
(i) L_A(h)=o(m), since its strict middle-plus-internal-cluster hole count is o(m);
(ii) the number of cluster-middle cross pairs with distance <=2h is o(m).
Every middle mark within h of either linear endpoint forms such a pair with every mark of that end's cluster, since s=o(h). Thus the number of middle marks in each width-h endpoint strip is o(sqrt(m)). All pairs producing a distance >=v-h must have one point in each such strip. Conversely every E_L x E_R pair has this property eventually. Sidon uniqueness therefore gives

    C_A(h)=(1/2+o(1))m,
    P_A(h)=(1/2+o(1))m,    Z_A(h)=o(m).

This is an exact leading-order profile for every admissible scale, not an assumed distribution of cyclic defects. It says the missing classes CANNOT supply the desired short-hole contradiction merely from the previously proved necessary conditions; they are scarce at all these scales. A genuine contradiction would require an additional structural theorem.

Also k=m+(gamma+o(1))sqrt(m), so globally

    P_A-Z_A=(gamma+o(1))m^(3/2).

For M_A alone, |M_A|=m+(gamma-sqrt(2)+o(1))sqrt(m), so globally Z_middle-P_middle=(sqrt(2)-gamma+o(1))m^(3/2). Thus an inverse assertion that either the full saturator or its middle has both defect counts o(m) is incompatible with cardinality alone. For the full set even P_A=o(m) is impossible; for the middle even Z_middle=o(m) is impossible. This does NOT rule out a different inverse theorem about suitably normalized or signed defects.

## 4. A single deterministic trim preserving ALL admissible short scales

The cardinality mismatch can be removed, without destroying the short-cover hypothesis. Assume k>=m, K=k-m=O(sqrt(m)), and preserve both endpoint clusters. For H0=floor(m^(3/2)), assign every middle point a weighted degree in A: sum of 1/sqrt(d) over its incident pairs of positive distance d<=H0. By Sidon uniqueness the sum of weighted degrees over all middle points is at most

    2 sum_{d=1}^{H0} 1/sqrt(d) <= 4 sqrt(H0).

Delete the K middle points with the smallest weighted degrees; enough middle points exist for large m. Their summed weighted degrees are at most 4K sqrt(H0)/|M_A| = O(m^(1/4)). For every integer h<=H0, each lost distance <=h costs at least 1/sqrt(h) in that summed degree (double counting only helps). Hence the single trimmed set B of cardinality m obeys simultaneously

    0 <= L_B(h)-L_A(h) <= 4K sqrt(h H0)/|M_A|
                       = O(m sqrt(h/m^(3/2))).

No random choices or separate trim for each scale are required. For every admissible h this loss is o(m). All original cross-cluster distances survive, and C_B(h)<=C_A(h), so C_B(h)=(1/2+o(1))m too. Combining section 3 and exact defect balance,

    P_B(h)=(1/2+o(1))m, Z_B(h)=o(m),
    Z_B=P_B >= (1/2-o(1))m,
    Z_B-Z_B(h) >= (1/2-o(1))m.

Thus IF a saturator exists, there is a cardinality-preserving, concentrated, almost-short-covering set with at least half a core's worth of missing cyclic classes OUTSIDE every admissible short scale. This is a conditional necessary profile, not an unconditional counterexample to a localization theorem that would rule saturation out. It pinpoints what such a theorem must defeat. A trimmed set need not itself attain the smoothing coefficient.

## 5. Cut locking (additional independent geometric consequence)

The bulk-cluster budget applies to ANY linear Sidon readout with k=sqrt(v)+O(v^(1/4)). For two saturated endpoint clusters the containing cyclic seam interval has length o(v^(3/4)) and contains (sqrt(2)+o(1))v^(1/4) marks. If another valid cut lies outside that seam interval (allow the one-residue boundary convention), the whole seam becomes a single contiguous linear cluster with that many marks. Its squared normalized occupancy tends to 2, contradicting the single-cluster budget <=1. More precisely along any sequence meeting the hypotheses, for all sufficiently large indices every valid cut lies inside the chosen seam interval or at its boundary: otherwise select the offending subsequence and apply the budget to its readouts. Thus all Sidon-compatible cuts are confined to o(v^(3/4)) positions; this does not prove unique cut. The cyclic defect ledger is cut-invariant but feasible cut locations are not.

## 6. Next exact target and limits

The strongest immediately available inverse result is NOT global almost-perfection; it is the explicit signed defect profile (positive short defects, negative defects elsewhere after cardinality correction), plus cut locking. The near-perfect cyclic repair lane is excluded; macroscopic replacement with a genuinely defective difference spectrum is not. Seek a cross-scale constraint on this signed spectrum, or prove the defect profile is incompatible with the boundary renewal measure and global Sidon uniqueness. A plain counting or variance repetition at the same intermediate scale cannot provide that extra ingredient.

The existing PR33 winding inequality and native seam bound remain unchanged. An independent C++ replay of the PR33 exact fixtures reproduced 1686 cores, 79838 outside-mark cases, 6444216 deletion cases, 3569238 valid completions, 92886 window checks. New replay (python3 cyclic-defect-replay.py) checks all odd v=5..17, sets containing 0 of size <=6 that are Sidon, every short scale, all Sidon-compatible cuts, and every translate of six verified perfect cores. It also checks a finite deterministic trim certificate with exact integer weights (see script). No Lean/lake executable in this runtime; no Lean build or axiom audit. No novelty verification or new #30 upper bound.
