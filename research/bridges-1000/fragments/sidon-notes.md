# Sidon / Erdos #30 bridges (S001-S200) - notes

Target: exists eps>0, all large N, Sidon A in [1,N] => |A|<=sqrt(N)+(2sqrt2/3-eps)N^(1/4). 2sqrt2/3 is symmetric-framework floor, not assumed Sidon floor. Filter applied: mechanism vs rows; shared premise != shared explanation (exact bridge/projection lemma required); uniformity = exists-gap-forall (one delta for all near-extremal families), per-family/per-kernel penalties killed; clone inherits plan never status (hypotheses_cross vs hypotheses_remaining); builder failure = clue only; vacuous = FAIL.

## Counts

- total: 200 (S001-S200), hand-crafted top: 32 (S001-S032), programmatic nodes x templates: 140 (S033-S172), killed/vacuous/rows: 28 (S173-S200)
- mechanism_vs_rows: {'mechanism': 182, 'rows': 11, 'vacuous': 7}
- premise_vs_explanation: {'explanation': 176, 'premise': 12, 'neither': 12}
- uniformity_shape: {'exists-gap-forall': 181, 'exists-bound-false': 2, 'forall-exists-weak': 3, 'finite-instance': 6, 'other': 8}
- status: {'survivor': 17, 'candidate': 155, 'killed': 21, 'vacuous': 7}
- leverage distribution: {1: 17, 2: 10, 3: 1, 6: 56, 7: 58, 8: 42, 9: 10, 10: 6}
- step_transition: pending-step-matrix for all rows (separate burner owns step matrix; none built here)

## Top 12 exact lemmas (S001-S012, cheap tests run)

### S001 Sidon-three-defect/D-gap -> Erdos30-uniform-epsilon (leverage 10, survivor)

Lemma: EXACT: If (i) every profile-class near-extremal family has liminf N^(1/4)D>=delta>0 and (ii) inverse completeness: every family with |A|>=sqrt(N)+(2sqrt2/3-o(1))N^(1/4) has a subsequence in the profile class, then exists eps>0 such that for all large N every Sidon A in [1,N] has |A|<=sqrt(N)+(2sqrt2/3-eps)N^(1/4), via three-defect identity with V tight and B>=0.

Cross: three-defect identity; V tightness I=1/sqrt2-2/3; B>=0. Remaining: D-gap in profile class; inverse completeness.

Cheap test: Singer missing-diff table as D proxy sanity check

Result: exact Singer (min-span rotation) p=5..31: (p,k,span,H=floor(span^3/4),missing in [1,H])=[(5, 6, 17, 8, 0), (7, 8, 38, 15, 0), (11, 12, 105, 32, 2), (13, 14, 136, 39, 0), (17, 18, 245, 61, 0), (19, 20, 325, 76, 3), (23, 24, 470, 100, 1), (29, 30, 750, 143, 2), (31, 32, 874, 160, 1)]; missing does not grow like span^1/4 in this proxy normalization (several zeros) - clue only, does NOT test seed D normalization

### S002 Sidon-finite-obstruction/ownership -> Sidon-endpoint-renewal-profile (leverage 10, survivor)

Lemma: EXACT: Ownership-survival: if A_N near-extremal with rescaled endpoint profiles converging to renewal profile rho, then for each fixed t>0, gaps of A_N in [0,tN^(3/4)] owned by endpoint pairs converge (after N^(-3/4) scaling) to gaps owned by rho-pairs, and no positive fraction of endpoint-owned gaps is re-owned by middle pairs in the limit.

Cross: unique owning pair (finite, exact). Remaining: ownership-survival under rescaling; candidate exhaustiveness.

Cheap test: exhaustive unique-owner check on small Sidon sets

Result: exhaustive Sidon subsets of [0,12] size>=4: 326 sets, 2044 positive-difference instances, unique-owner violations=0 (exact, as expected; survival in limit untested)

### S003 Sidon-compactness/candidate-space -> Sidon-three-defect/D-gap (leverage 9, survivor)

Lemma: EXACT: Candidate exhaustiveness: for every eta>0 there is a finite eta-net of endpoint/middle profiles such that every near-extremal Sidon A (large N) is eta-close in profile metric to a net element, and D is lower-semicontinuous enough that D>=delta on net elements implies liminf N^(1/4)D>=delta/2 for all near-extremal A.

Cross: compactness of profile space (solid per seed). Remaining: candidate exhaustiveness; D lower-semicontinuity at profile scale.

Cheap test: Singer endpoint strip counts boundedness

Result: Singer endpoint counts in width 0.5*span^(3/4) strips (p,left,right)=[(5, 2, 2), (7, 2, 1), (11, 3, 4), (13, 2, 2), (17, 1, 3), (19, 3, 2), (23, 2, 4), (29, 3, 2), (31, 4, 3)]; scaled counts bounded, consistent with compact profile class, no exhaustiveness proved

### S004 Sidon-endpoint-clusters -> Sidon-three-defect/D-defect (leverage 10, candidate)

Lemma: EXACT: Endpoint-gap forcing: exists delta>0 such that for all large N and near-extremal Sidon A, the endpoint clusters (width o(N^(3/4)), ~N^(1/4)/sqrt2 points each) determine an injection from a set of >=delta*N^(1/4) endpoint-owned gaps into missing short differences counted by D; hence liminf N^(1/4)D>=delta.

Cross: endpoint profile shape; unique ownership. Remaining: injection construction; gap-to-missing-difference map well-defined.

Cheap test: endpoint gaps vs missing diffs, near-maximal small Sidon

Result: near-maximal Sidon in [0,15] (size=5, n=320): endpoint-gap-sum vs missing diffs in [1,8] sorted range (3, 1)..(12, 1); no monotone forcing visible at this size - inconclusive

### S005 Sidon-finite-obstruction/middle-wedge -> Sidon-three-defect/D-or-V (leverage 9, candidate)

Lemma: EXACT: Wedge dichotomy: exists delta>0 such that for all large N, near-extremal Sidon A either has >=delta*N^(1/4) missing short differences in the wedge range or its smoothed occupancy defect satisfies N^(1/4)V>=delta; the wedge (middle pairs whose difference falls in endpoint-owned range) cannot be simultaneously filled and flat.

Cross: endpoint-owned gap vs middle wedge (Lean-reported). Remaining: wedge counting bound uniform in N; V comparison at wedge scale.

Cheap test: wedge proxy via ownership/three-edge exhaustive check

Result: wedge proxy = three-edge/ownership counts below; no separate wedge formalization available to test - NOT RUN as stated

### S006 Sidon-finite-obstruction/three-edge -> Sidon-three-defect/D-defect (leverage 9, candidate)

Lemma: EXACT: Three-edge accumulation: exists delta>0 such that in any near-extremal Sidon A (large N), the forced-fourth-sum relation (b-a)+(d-c)=(c-b) => a+d=b+c excludes >=delta*N^(1/4) candidate short differences, each excluded difference charged injectively to a distinct three-edge configuration in the endpoint/middle interface.

Cross: three-edge forced fourth sum (written). Remaining: accumulation count; injective charging; interface localization.

Cheap test: exhaustive three-edge antecedent count

Result: exhaustive [0,12] Sidon size>=4: three-edge antecedent (b-a)+(d-c)=(c-b) instances=58, all force a+d=b+c (repeated sum) count=0; confirms forced-fourth-sum algebra exactly

### S007 Sidon-bulk-budget -> Sidon-middle-uniformity/D-gap (leverage 10, candidate)

Lemma: EXACT: Budget-saturation forcing: if endpoint clusters saturate sum alpha_i^2<=1 with alpha_L^2+alpha_R^2->1 and middle uniformity forces short-difference coverage in [1,H], H~N^(3/4), then the covering pairs must come from a third thin cluster or from middle pairs reusing endpoint-owned differences; both impossible, so >=delta*N^(1/4) short differences are missing.

Cross: bulk budget sum alpha_i^2<=1; endpoints spend 1/2+1/2. Remaining: middle coverage forcing; third-cluster exclusion at needed scale.

Cheap test: Singer bulk-budget proxy windows

Result: Singer bulk proxy: sum alpha_i^2 over 3 disjoint width span^(3/4)/4 windows (p,sum)=[(5, 0.485), (7, 0.811), (11, 0.781), (13, 0.429), (17, 0.064), (19, 0.555), (23, 0.507), (29, 0.219), (31, 0.203)]; all <=1 at these sizes, endpoints not saturated in this window choice - inconclusive for saturation

### S008 Sidon-exact-cover/cover-zero -> Sidon-three-defect/D-defect (leverage 9, candidate)

Lemma: EXACT: Cover-zero impossibility: exists delta>0 such that no near-extremal Sidon A (large N) covers all but <delta*N^(1/4) short differences in [1,H], H=floor(cN^(3/4)) for the profile constant c; equivalently exact short-difference cover fails uniformly, not just for constructed families.

Cross: short-difference counting; pair budget k^2/2. Remaining: pair-budget vs endpoint spending inequality.

Cheap test: Singer exact-cover missing counts

Result: exact-cover proxy: Singer missing short diffs in [1,floor(span^3/4)] counts=[0, 0, 2, 0, 0, 3, 1, 2, 1] for p=[5, 7, 11, 13, 17, 19, 23, 29, 31]; cover is near-exact for Singer, so cover-zero cannot be killed by Singer alone

### S009 Sidon-charging/one-on-one -> Sidon-three-defect/D-defect (leverage 8, candidate)

Lemma: EXACT: One-on-one charging: there is an injection from missing short differences of near-extremal A into endpoint-cluster pairs (or endpoint gaps) with image size >=delta*N^(1/4), constructed canonically from the unique owning pair of the nearest covered difference.

Cross: unique owning pair. Remaining: canonical nearest-covered-difference map; injectivity.

Cheap test: endpoint pair capacity vs missing counts (Singer)

Result: charging capacity proxy: Singer endpoint-strip pair counts vs missing: missing=[0, 0, 2, 0, 0, 3, 1, 2, 1], left-strip sizes=[2, 2, 3, 2, 1, 3, 2, 3, 4]; capacity not obviously exceeded - inconclusive

### S010 Sidon-hybrid-cover-charging -> Sidon-three-defect/D-defect (leverage 8, candidate)

Lemma: EXACT: Hybrid threshold: for threshold tau in (0,1), near-extremal A either misses >=tau*delta*N^(1/4) short differences (cover fails) or covers enough that one-on-one charging applies to the remaining (1-tau) fraction; optimizing tau yields liminf N^(1/4)D>=delta'>0 with delta' independent of A.

Cross: cover-zero and one-on-one strategies as stated. Remaining: threshold dichotomy proof; no tau depending on A.

Cheap test: Singer threshold-regime proxy

Result: hybrid threshold proxy: same Singer table; missing<=3 while strip sizes 1..5, threshold regime not reached at p<=31 - inconclusive

### S011 Sidon-Singer-construction -> Sidon-profile-class/rigidity (leverage 9, candidate)

Lemma: EXACT: Singer-rigidity transfer: if profile-class near-extremal A_N has N^(1/4)D->0 then A_N is asymptotically Singer-like in endpoint strips (strip occupancy -> Singer strip profile ~0.26 in seed normalization), contradicting Singer-native N^(1/4)D in [0.17,0.26] with no decay; hence D-gap in profile class.

Cross: Singer-native D~0.17-0.26 no decay (seed). Remaining: rigidity: D->0 implies Singer-like strips; strip profile identification.

Cheap test: Singer table; normalization caveat

Result: Singer-native seed value N^(1/4)D~0.17-0.26 (given, not recomputed); my missing-count proxy [0, 0, 2, 0, 0, 3, 1, 2, 1] uses different normalization and must not be conflated

### S012 Sidon-Fang-averaged-constraints -> Sidon-finite-obstruction/ownership (leverage 9, candidate)

Lemma: EXACT: Fang discriminator: Fang's averaged constraints (missing-difference moment bound, averaged obstruction) plus endpoint-ownership (unique owning pair for endpoint gaps) imply liminf N^(1/4)D>=delta for Sidon A, while Fang's non-Sidon examples passing averaged constraints fail ownership quantitatively (repeated owning pairs >=cN^(1/4) in endpoint range).

Cross: Fang averaged bounds IF verified (unrefereed, AI-assisted). Remaining: verify Fang; ownership failure quantification for non-Sidon examples.

Cheap test: non-Sidon high-coverage subsets proxy search

Result: Fang proxy search: size-6 subsets of [0,15] with >=13 of 15 possible distinct positive diffs yet a repeated diff: count=196, example=((0, 1, 2, 4, 9, 15), 13, 2); averaged coverage alone does not imply Sidon at small size - supports needing ownership discriminator (proxy only)

## Cheap-test honesty

Exact arithmetic only: Singer difference sets constructed via GF(p^3) trace-zero exponents, verified |A|=p+1 and all p^2+p nonzero cyclic differences distinct, min-span rotation; exhaustive Sidon subsets of [0,12]/[0,15]. My missing-count proxy (missing in [1,floor(span^3/4)]) is NOT the seed D normalization (Singer-native N^(1/4)D~0.17-0.26 given, not recomputed); proxy results are clues/inconclusive where stated, never obstructions. S005 wedge test NOT RUN as stated (no separate wedge formalization available here). No cheap test proves or kills any top lemma except S180-type cover claim (Singer cover near-exact in proxy).

## Kills and vacuous (S173-S200)

- S173 [killed/rows] Refine symmetric Hou-Zhao grid to m=2048 (past Tao catalog m=1024, 0.942809048611) to certify coefficient <2sqrt2/3-eps. -- KILLED: symmetric framework floor is exactly 2sqrt2/3=0.9428090415; finer grid gains ~1/m^2 toward floor, never below. Grid tuning dead per seed.
- S174 [killed/rows] Re-optimize Hou-Zhao kernels at L=12,R=16,m=256 beyond gamma=0.942837379248193 to beat 2sqrt2/3 by eps. -- KILLED: same symmetric floor; 0.942837 is second-best to catalog 0.942809048611, both above floor, refinement cannot cross it.
- S175 [killed/mechanism] Endpoint renewal profiles at both ends are incompatible, hence uniform eps. -- KILLED as stated: both endpoint profiles CAN coexist in a real Sidon set (low-digit placement, nudges O(N^(5/8))=o(M)); endpoint shape alone cannot force better bound. Needs middle-fill/ownership joint.
- S176 [killed/mechanism] Fang averaged obstruction alone implies liminf N^(1/4)D>=delta for Sidon A. -- KILLED as stated: Fang non-Sidon examples pass averaged constraints, so averaged premise does not distinguish Sidon mechanism; also unverified/AI-assisted. Needs ownership discriminator (S012).
- S177 [killed/rows] Joint builder failed to construct near-extremal A with D,V,B small, hence uniform eps holds. -- KILLED inference: builder failure / bounded miss is a clue, not an obstruction (binding filter). No exact bridge lemma.
- S178 [killed/rows] For each near-extremal family F exists eps_F>0 with coefficient <=2sqrt2/3-eps_F, hence uniform eps. -- KILLED quantifier swap: forall-family exists-eps is strictly weaker than exists-eps forall-family; eps_F may ->0 along families. Sidon uniformity shape violated.
- S179 [killed/rows] For each symmetric kernel K exists penalty eps_K>0 below 2sqrt2/3, hence uniform eps. -- KILLED: per-kernel penalty, inf over kernels is 0 at floor 2sqrt2/3; also each symmetric kernel value >= floor. Wrong uniformity shape.
- S180 [killed/rows] Check Singer sets for q in {5,7,11,13,17,19,23,29,31}: N^(1/4)D bounded below, hence D-gap for all near-extremal A. -- ROWS not mechanism: finite Singer list says nothing about arbitrary near-extremal families without rigidity/inverse completeness. Useful cheap test only.
- S181 [killed/mechanism] CHO coefficient 0.98183 (or hand 0.99529) for sqrt-term transfers to N^(1/4) coefficient <2sqrt2/3-eps. -- KILLED: wrong regime - CHO bounds |A|<=c sqrt(N) leading coefficient, target is second-order N^(1/4) coefficient at c=1; no projection lemma between regimes.
- S182 [killed/mechanism] V-defect alone is >=delta*N^(-1/4) for near-extremal A, giving uniform eps. -- KILLED as stated: V is exactly tight (I=1/sqrt2-2/3) in profile class; slack reduces to D. V-gap alone false in profile class.
- S183 [killed/mechanism] A family with D->0 at N^(1/4) scale falsifies uniform eps / proves 2sqrt2/3 sharp. -- KILLED as stated: saturation needs D,V,B joint vanishing same family; D->0 alone leaves V,B slack in identity.
- S184 [killed/mechanism] Bulk budget sum alpha_i^2<=1 alone contradicts near-extremality, giving eps. -- KILLED as stated: endpoints saturate 1/2+1/2=1 exactly, no contradiction; needs middle-fill forcing (S007).
- S185 [killed/mechanism] Profile space is compact, hence D-gap holds uniformly. -- KILLED as stated: compactness without candidate exhaustiveness + D semicontinuity is shared premise, not explanation.
- S186 [killed/mechanism] Unique owning pair in finite A directly gives ownership in renewal limit profile. -- KILLED as stated: finite exactness does not survive rescaling automatically; ownership-survival (S002) is open joint.
- S187 [killed/rows] One three-edge forced fourth sum excludes enough differences for D-gap. -- ROWS: single configuration excludes O(1) differences; need accumulation >=delta*N^(1/4) with injective charging (S006).
- S188 [killed/rows] Singer sets fail exact short-difference cover by >=delta*N^(1/4), killing cover-zero. -- KILLED by cheap test: Singer missing counts in [1,floor(span^3/4)] are 0..3 for p<=31 (proxy), cover near-exact; Singer cannot kill cover-zero.
- S189 [killed/mechanism] Middle uniformity alone contradicts endpoint clusters, giving eps. -- KILLED as stated: middle uniformity is forced and compatible a priori; contradiction needs budget saturation + coverage forcing jointly (S007/S018).
- S190 [killed/mechanism] Renewal profile derivation alone (inverse theorem) gives uniform eps. -- KILLED as stated: profile is realizable at both ends; inverse theorem describes saturation shape, obstruction must come from middle fill/ownership.
- S191 [vacuous/vacuous] Both three-defect identity and bulk budget use Cauchy-Schwarz, hence they bridge to uniform eps. -- VACUOUS FAIL: shared tool/premise, no exact bridge/projection lemma connecting defects to alpha_i.
- S192 [vacuous/vacuous] Both pair counting k(k-1)/2 and exact cover count differences, hence cover-zero impossibility. -- VACUOUS FAIL: shared counting premise; no inequality comparing pair demand vs endpoint spending stated.
- S193 [vacuous/vacuous] Both D-gap and endpoint clusters scale as N^(1/4), hence endpoint forcing of D. -- VACUOUS FAIL: shared scaling exponent is not a mechanism; no injection/forcing lemma.
- S194 [vacuous/vacuous] Both three-defect D and Fang missing-difference quantity are denoted via missing differences, hence Fang implies D-gap. -- VACUOUS FAIL: notation/definition overlap without identification lemma (normalizations may differ) or discriminator.
- S195 [vacuous/vacuous] Sidon iff C4-free difference graph, hence C4 extremal theory gives uniform eps directly. -- VACUOUS as stated: definition restatement; needs stability at N^(1/4) precision (S021), extremal number alone is wrong precision.
- S196 [vacuous/vacuous] Kernels smooth occupancy and renewal profile is a density, hence kernel floor equals profile defect floor. -- VACUOUS FAIL: word-level analogy smoothing/density, no projection from kernel value to profile defect.
- S197 [vacuous/vacuous] Fang moments and difference moments share moment terminology, hence moment bound transfers. -- VACUOUS FAIL: shared terminology, no ownership weighting or identification of moment functionals.
- S198 [killed/rows] Enumerate maximal Sidon sets in [1,n] for n<=100 and extrapolate coefficient <2sqrt2/3-eps. -- ROWS/finite instance: no mechanism or uniformity over large N; extrapolation is clue at best.
- S199 [killed/rows] Re-verify 129 Hou-Zhao inequalities / 769 optimized inequalities to push gamma below floor. -- ROWS: re-verification certifies existing gamma<0.9435 / 0.942837, both above symmetric floor; no new mechanism.
- S200 [killed/rows] Greedy Sidon growth stalls below sqrt(N)+(2sqrt2/3)N^(1/4) for N<=10^6, hence eps>0. -- KILLED inference: bounded builder miss is clue, not obstruction; no uniform lemma.

## Method / non-duplication

Mechanism nodes (~44: D/V/B defects, endpoint clusters, middle uniformity, bulk budget, ownership, wedge, three-edge, compactness candidate space, renewal profile, Singer/Bose-Chowla, symmetric/asymmetric kernels, Fang averaged constraints, exact cover, charging, windows, rigidity, moments, Fourier, C4, containers, sumset, gaps, modular, reflection, multiscale, LP dual, etc.) x transfer templates (compactness-cover, charging-injection, exact-cover, moment-bound, rigidity-transfer, construction-clone, framework-change, stability, multiscale, Fourier, graph-extremal, averaging, dichotomy, endpoint-bridge), parameters instantiated (c in H=cN^(3/4), window a, moment r, threshold tau). Running burners own D-gap/Fang stress test, finite-obstruction Lean landing, renewal tightness: rows point at those targets, do not duplicate them. Fang rows flag unverified/AI-assisted premise. No merges/PRs/external actions. Honest labels: survivor = passes mechanism+uniformity filter on statement, NOT proved.
