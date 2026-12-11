# Collatz bridges fragment — 300 candidates (C001–C300)

Date: 2026-12-10. Scope: Collatz-internal and Collatz-endpoint bridges for the 1000-bridges search. Seed consumed, not redone: `~/workspace/collatz/bridge/BRIDGE-GRAPH.md` (28 nodes / 23 edges, MB1 top actionable, MB6 container proposed, MB-FP done) plus seed state in task (atlas 54 mod 1536 PR #56, #69 → 426/432 mod 12288, #68 paid-path discharge built / arithmetic certificates not assembled, StepOn spine modulo 4 Principia imports with 222 survivors, deep-seam clocks, connectivity iff, SWING, rank V trichotomy K=1769481, 180/222 H_S=∞, census slope 0.90 / δ≈0.10, Markov mixing, ranked-tests verdict). M18 update consumed: Velazquez pre-report layer dead in form — 1338/1338 parents refinement-uncoverable, 0 fully missing-data, subclasses 2,189,776 = 1,280,454 missing-data (58.47%) + 909,322 mathematical (41.53%); label exactly: "Def-6.3 pre-report refinement only; computational replay, Lean pending." One mechanism-level credit, not 1338 wins.

Honest labels: this is a search fragment, not a proof. Nothing here is claimed proved without exit 0 + standard axioms; LEAN/COMP/WRIT labels are inherited from seed where stated and were not re-run except cheap tests below. `status=survivor` = mechanism candidate passing Sven filter and not killed by seed/cheap test; `candidate` = mechanism with exact missing lemma, untested or conditional; `killed` = exact obstruction (mechanism) or rows=batch (row-level, killed *as a bridge*, batch value noted); `vacuous` = trivial chart/identity/coincidence only. Clone rule throughout: `hypotheses_cross` = established on far side, `hypotheses_remaining` = still to prove there; clone inherits proof plan, never status. Uniformity: Collatz shape is `forall-survivor-rule` (rule for every survivor, depth may depend on survivor), never uniform clock (`exists-bound-false`). Bounded misses are clues, not kills, unless exact obstruction stated. `step_transition=pending-step-matrix` on all 300 rows (step-matrix burner owns that machinery; not built here).

## Method

40 hand-crafted mechanism candidates (C001–C040) with exact lemmas, then programmatic generation (python) over mechanism nodes × transfer templates, then explicit rows and vacuous sections. Nodes (~56): atlas classes mod 1536/12288/98304/786432, StepOn Residual11, Profile214, Q(b)/Q(b0), arms 56+81j / 4526+6561j, 13 progressions, paid47, strict8, gate-free2, bridges106, contingency M1, BC-F M6, two-sided/SWING, backward tree, label representative, blocker cliques C1–C4/fingerprint, rank V bands/trichotomy, deep seam/gate adapter, connectivity/components, coalescence atlas, Markov Chain A/B + reversibility, census shells/δ, S-density/Lemma D, cycle word budgets, Mersenne, PP-0008, M3, M5, Velazquez lanes/subclasses/Lemma B, Nashida escapes, Lee, Karadzhov, Samotij lemmas, Bellman rule, search matrix. Templates: rule-transfer, certificate-assembly, component-separation, rank-descent, label-representative, gate-path, compactness/branch-exclusion, counting/container/fingerprint, spectral/reversibility, 2-adic shadow (modulus refinement), 3-adic shadow (arm residues mod 9), invariance-meeting, blocker-grouping, backward-tree, forward-descent, clone-transfer. Every row names specific source/target objects and a checkable lemma or exact missing lemma; no filler rows (300 unique bridge_lemma strings, validated).

## Counts by class

- mechanism_vs_rows: mechanism=181, rows=70, vacuous=49
- status: candidate=132, killed=103, survivor=16, vacuous=49
- premise_vs_explanation: explanation=146, neither=74, premise=80
- uniformity_shape: exists-bound-false=5, exists-gap-forall=14, finite-instance=136, forall-survivor-rule=145
- leverage: 1=49, 10=4, 2=4, 3=74, 4=28, 5=36, 6=43, 7=33, 8=22, 9=7
- mechanism×status: ('mechanism', 'candidate')=132, ('mechanism', 'killed')=33, ('mechanism', 'survivor')=16, ('rows', 'killed')=70, ('vacuous', 'vacuous')=49
- Sections: C001–C040 hand mechanism; C041–C181 generated mechanism (13 progressions×3, discharge×targets, atlas splits, Markov, counting graphs, seam, rank bands, cycle words, external clones); C182–C251 rows (paid47×15, survivors×15, atlas426×15, strict8, bridges106×10, gate-free2, Velazquez witnesses×5); C252–C300 vacuous (halving charts, relabelings, numeric coincidences, search machinery, degenerate graphs/renamings).

## Top 15 (exact lemmas + cheap tests)

Cheap tests were run in python exact arithmetic / small-instance iteration (shortcut map T). Pass = necessary condition only unless stated; inconclusive is recorded honestly.

### C001 M1-contingency-BlockingSource → StepOn-Residual11 (leverage 10, survivor, explanation, forall-survivor-rule)

Lemma: MB1: forall shortcut-invariant P and survivor j (incl. the 180/222 with H_S=inf), L3 (no BlockingSource B=b(j) at any 1<n<=N implies P n iff P 1 on [1,N]) + L5 (genuine orbit representatives of arms 56+81j and 4526+6561j in paid interval [1,n*-1] imply Q(298+432j)) + arms_normalisation + adjacent imply Q(b(j)); depth/representative may depend on j, no uniform clock

Why: Top actionable MB1 in BRIDGE-GRAPH; contingency COMP 222/222 in-window and 1722/1722 out-of-window; only route to rank payment for H_S=inf survivors

Cheap test: Exact T^4 arm identities T^4(298+432j)=56+81j and T^4(9(298+432j)-1)=4526+6561j for j<5000; j=640 arms reach 1 in 38/65 steps — Result: PASS necessary identities; L3/hblock not tested here (seed: L3 Lean attempt failed to build, sorryAx) - inconclusive for MB1 itself

Crossed: arms_normalisation and meeting_five LEAN standalone; contingency closure COMP. Remaining: L3 and L5 as Lean theorems; hblock certificate assembly; Residual11 audit E2.

### C002 atlas-54-classes-mod1536+paid-path-68 → unrestricted-Collatz-endpoint (leverage 10, survivor, explanation, forall-survivor-rule)

Lemma: For every one of the 426 remaining classes mod 12288 (54 classes mod 1536 split 8-fold in PR #69, 6 coalescing) there is a valid paid path (PR #68 discharge form) whose arithmetic certificate assembles end-to-end, with path length allowed to depend on the class; closing all 426 plus atlas reduction PR #56 implies Collatz for every positive integer

Why: Atlas reduction merged PR #56 kernel+axiom checked per seed; #69 leaves 426; #68 discharge built but arithmetic certificates not assembled - assembly rule is the mechanism, 426 certificates alone are rows

Cheap test: Exact arithmetic 54*8=432, 432-426=6 coalescing, densities 54/1536=9/256 to 426/12288=71/2048 — Result: PASS arithmetic; certificate assembly itself untested here - inconclusive

Crossed: atlas reduction to 54; split to 432; paid-path discharge form. Remaining: uniform certificate-assembly lemma; arithmetic certificates for 426 classes; no uniform path-length bound claimed.

### C003 connectivity-P(b)-iff-P(9b-1) → Q(b)-for-all-b (leverage 10, survivor, explanation, forall-survivor-rule)

Lemma: For all b: (forall shortcut-invariant P, P(b) iff P(9b-1)) iff there is a finite path from b to 9b-1 using shortcut steps and paid comparisons (path length may depend on b); a separating invariant component is the exact converse obstruction

Why: Seed connectivity iff (Sven, zero axioms) with separating-component converse; turns Q(b) into a finite-path existence rule per survivor rather than a clock bound

Cheap test: Asynchronous orbit meeting T^s(b)=T^t(9b-1), s,t<=600, for 2<=b<2000; synchronous T^t(b)=T^t(9b-1) counted separately — Result: PASS analogue: async meeting 1998/1998, max time 151; synchronous only 1126/1998 - clue that paid comparisons/asynchrony are essential, not a kill

Crossed: iff characterization and converse (seed, zero axioms). Remaining: construct paid-comparison path for each survivor class; identify separating components if any.

### C004 deep-seam-descent-clocks-1+14 → paid-gate-adapter-arm1 (leverage 9, candidate, explanation, forall-survivor-rule)

Lemma: For all z with 2^13|z and z=2 mod 3, clocks z/2 and 1+6561z/8192 are both <z (1+14 descent); missing lemma: there exists a mapped parent b(z) and a paid-gate adapter carrying this seam descent to a paid comparison discharging arm1 under z-scale rank for every such seam survivor

Why: Seed: seam clocks below z but arm1 unpaid under z-scale rank, no mapped parent b(z), adapter existence open - adapter is the exact missing mechanism; UPDATE adapter verdict complete Dec10 21:00: no uniform adapter for whole deep-seam class and no obstruction - single universal template impossible at any budget, 351 uniform charts length<=32 cover 50.99% density exact (62.2% a=13, ~18% a>=20), uncovered 49.01% every a>=13, logic reframing Lean-checked zero axioms PaidGateGlue.lean, threshold step O-8 assumed not pinned

Cheap test: Exact check on 67 values z<8192*200 with 8192|z, z=2 mod 3: z/2<z and 1+6561z/8192<z, second clock integral — Result: PASS clock inequalities; adapter existence untested - inconclusive; adapter verdict per seed update, not re-run here

Crossed: both descent clocks below z. Remaining: finite atlas cover-all with budget <=Kw OR o(Kz) construction / recursive-adapter complexity lower bound; O-8 threshold lemma or unboundedness S cap Residual11; S-ray lemma (no required progression in S) or profinite invariant; mapped parent b(z) reframed as budget R + gate cost G(z).

### C005 M6-BC-F-forward-descent → StepOn-Residual11 (leverage 9, survivor, explanation, forall-survivor-rule)

Lemma: For every survivor j, each arm 56+81j and 4526+6561j descends (depth may depend on j; F=500 observed in census, not claimed uniform) to a paid label u in S with u<=b(j)/196609, hence V(u)=u<b(j)=V(b(j)) and Q(b(j)) follows by invariance plus q_of_sparse_below

Why: BC-F COMP 222/222 and 1722/1722, independent of M1; paid-label rank drop is mechanism; note 1769481=9*196609 so unpaid label would only give V(u)<=9b(j), paidness is load-bearing

Cheap test: Generic descent check j=1000..2999: both arms reach <=b(j)/196609 within 500 steps; exact factor 1769481/196609=9 — Result: PASS descent necessary condition 2000/2000, worst hitting time 277; paid-label membership not checked here (seed COMP) - inconclusive for full lemma

Crossed: forward descent closure COMP; rank factor arithmetic. Remaining: uniform-in-j proof that landing label is paid/in S; Lean form; variable depth, no F bound for all j.

### C006 two-sided-meeting-D48-SWING → Q(b0)-recovery (leverage 9, candidate, explanation, forall-survivor-rule)

Lemma: Conditional: if general two-sided definition is intended, for every survivor j there exist meeting witnesses within depth D(j) (D<=48 in census, not claimed uniform) to a certified node on both arms, and L3/L5 machinery converts the two meetings into Q(298+432j)

Why: Seed SWING: general definition saturates 222/222 at D=48 with 588 verified witnesses vs PIN narrow 0/1/2 dead end; reconciliation is prerequisite, both-arm relation dead end 0/1/2 stands for narrow form

Cheap test: Seed counts 159/207/217/220/222 at D=16/24/32/40/48 vs narrow 0/1/2 at D=16/24/32 — Result: INCONCLUSIVE: counts conflict by definition; bounded narrow misses are clue not obstruction until prior script/definition produced

Crossed: 588 witnesses verified under general definition (COMP). Remaining: SWING reconciliation; conversion of meetings to Q(b0) via L3/L5; uniform D not claimed.

### C007 bridges106-meetings → DischargedExt-StepOn (leverage 8, survivor, explanation, forall-survivor-rule)

Lemma: For each bridge_N meeting T^t(B)=T^t(9B-1) on B=10+144(r+2^d x), q_of_bridge_meeting: iterating shortcut-invariance along both segments proves Q(B) for every B in the progression; 81 hitting bridges discharge 646 cases, 645 new

Why: Meetings LEAN PR #36; discharge mapping COMP 81/81, 646/646; glue stated as target, ~10 lines; 222 survivors untouched so leverage is extension not closure

Cheap test: Logic check plus synchronous-meeting sample 1126/1998 for b<2000 shows meeting is sufficient not necessary; seed intersection 81 hit/25 miss below 2^31 — Result: PASS sufficiency logic; coverage is seed COMP, glue not Lean-built here

Crossed: 123 bridge meetings LEAN; intersection COMP. Remaining: q_of_bridge_meeting glue build; step alignment; Residual11 audit; above 2^31 unscanned.

### C008 strict8-families → StepOn-discharge (leverage 8, survivor, explanation, forall-survivor-rule)

Lemma: stepon_of_paid_adj: stepon_of_paid with adjacent_of_covered replaced by per-case Adjacent P j; for j in {72,144,285,336,801,813,1773,1936}, paid condition b(j),b0(j) in S plus Adjacent P j implies Q(b(j)), discharging all 8 strict families by one variant lemma

Why: MB4 mapped: paid condition 8/8 but Covered j=False for all 8 so stepon_of_paid does not apply; variant lemma is mechanism, 8 Adjacent certificates are its inputs

Cheap test: Exact T^5(3178+4608j)=298+432j for all 8 strict j — Result: PASS meeting_five instances; Adjacent certificates (34-262 steps each) not built here

Crossed: paid condition and T^5 rank decrease LEAN/COMP. Remaining: 8 Adjacent P j certificates; stepon_of_paid_adj Lean build.

### C009 blocker-cliques-C4-fingerprint → blocker-group-payment (leverage 8, candidate, explanation, forall-survivor-rule)

Lemma: C4-222 components K131+K74+K2+K2+13 isolates (shared blocker_parent): missing lemma - one payment argument per blocker group (97 groups on 1944 survivors, alpha=97) discharges every survivor in the group, so 97 group lemmas replace 1944 rows; fingerprint (a) holds at (R,beta)=(18,1/153), (b)/(c) at (q,R)=(2,17)

Why: MB-FP done per-graph; alpha=97 cap REAL COMP; container count does not bound survivors (separate killed row) but grouping by blocker is a candidate payment mechanism

Cheap test: Exact DP: min edges in any 18-subset of K131+K74+K2+K2+13 isolates is 1, density 1/C(18,2)=1/153; total edges 11218; fingerprint bound at s=17 is 3336216 vs exact 38776 ratio 86.04 — Result: PASS fingerprint arithmetic exactly; group-payment lemma untested - inconclusive

Crossed: fingerprint lemma per-graph COMP; alpha=97 cap. Remaining: lemma that shared blocker_parent implies shared payment; new conflict notion if counting is wanted.

### C010 atlas-splitting-54-to-426 → unrestricted-Collatz-endpoint (leverage 9, candidate, explanation, forall-survivor-rule)

Lemma: Splitting rule: refining modulus by factor 8 sends 54/1536=9/256 density to 426/12288=71/2048 (factor 71/72 per 3 bits, 6 of 432 coalesce); missing lemma: a rule guaranteeing a positive fraction of children coalesce at every refinement stage for every surviving class, iterating to empty

Why: Density decay is clue; mechanism would be per-class child-coalescence rule, not finer enumeration (rows); uniform depth not asserted

Cheap test: Exact density ratio (71/2048)/(9/256)=71/72 — Result: PASS arithmetic; one refinement step only - inconclusive, bounded decay is clue not proof

Crossed: one exact refinement step PR #69. Remaining: child-coalescence rule at arbitrary depth; exclude infinite unpaid 2-adic branch.

### C011 unpaid-class-tree-compactness → atlas-uniform-depth (leverage 8, candidate, explanation, forall-survivor-rule)

Lemma: Koenig compactness: finitely branching tree of unpaid residue classes has no infinite branch iff splitting depth is uniformly bounded; missing lemma: no 2-adic integer lies in unpaid classes at every depth (equivalently every 2-adic branch meets a paid comparison)

Why: Exact dichotomy separating mechanism (exclude infinite branch) from false uniform-clock hope; first-below clocks grow so depth bound cannot come from clock

Cheap test: Max first-below-self clock over odd n<2^k: k=10:81 (703), 14:105, 18:135, 20:183 — Result: PASS as warning: clocks grow with k, uniform clock bound is false shape; infinite-branch exclusion untested - inconclusive

Crossed: compactness dichotomy (general logic). Remaining: exclude infinite unpaid branch; relate 2-adic survivor to separating component.

### C012 cycle-word-budgets-181 → noNontrivialCycle-endpoint (leverage 9, candidate, explanation, forall-survivor-rule)

Lemma: For every cyclic marked-minimum budget word with a odd shortcut steps and b total steps, integral long-word equation x(2^b-3^a)=positive correction has no positive integral solution x except trivial cycle; closing cycleRoot_eq_one_of_integral_long_word plus 181 budgets gives noNontrivialCycle

Why: Cycle side is parallel open dependency; StepOn half alone never claims Collatz; word equation is mechanism, 181 budgets are rows feeding it

Cheap test: Exact ratio check: minimal b with 2^b>3^a for a=1,2,3,5,10,20 is 2,4,5,8,16,32 (necessary 2^b>3^a) — Result: PASS necessary arithmetic; integral long-word step open - inconclusive

Crossed: 181 budgets stated; external input F71 per graph. Remaining: cycleRoot_eq_one_of_integral_long_word; certified cycle-side import.

### C013 Mersenne-two-sided-pruning → rebuilt-rank-argument (leverage 7, candidate, explanation, forall-survivor-rule)

Lemma: Nine-edge contraction x=433+729t, y=303+512t, T^9(y)=x, factor 512/729: generalize contracting inverse residue classes to all 18822 request rays, pruning Mersenne family J=253+4374j and rebuilding rank on pruned sparse set

Why: COMP/WRIT conditional on Principia source-rule; points at rebuilt rank not current rank - clone inherits plan not status

Cheap test: Exact T^9(303+512t)=433+729t for t<2000 — Result: PASS identity; ray-wide generation and rank rebuild untested

Crossed: Mersenne elimination COMP/WRIT. Remaining: contracting classes for all rays; rebuilt rank argument; Lean certification.

### C014 PP0008-inverse-contraction → adjacent-comparisons (leverage 7, candidate, explanation, forall-survivor-rule)

Lemma: B(z): z~6z+1 contracts via z=27k-1, w=24k-1, w+1=(8/9)(z+1), T^2(w)=2z+1, T^3(6w+1)=6z+1, least-failure induction reduces to z~2z+1; missing: family of inverse transformations covering surviving climb>=4 classes, yielding P(1+xi) iff P(1+256xi) comparisons

Why: WRIT proof complete, Lean pending; replay 65536 cases 96.875% meet/reduce, 3.125% surviving progression-only

Cheap test: Exact identities T^2(w)=2z+1 and T^3(6w+1)=6z+1 for k=1..4999 — Result: PASS identities; climb>=4 coverage untested

Crossed: contraction identities and least-failure skeleton WRIT. Remaining: inverse family for climb>=4; Lean certification.

### C015 all-child-Bellman-rule → StepOn-Residual11 (leverage 8, candidate, explanation, forall-survivor-rule)

Lemma: Exact transition certificate T (complete children, no missing/spurious) + rank R with R(y)<R(x) for every child y in T(x) + Bellman step (P on all children implies P x) implies P x for all x by well-founded induction; instantiate T=contingency children, R=V

Why: REAL WRIT general rule E21; strict/paid instances crossed, contingency instance proposed until L3; rule itself discharges nothing

Cheap test: meeting_five T^5(b(j))=b0(j) for j<5000 as child-certificate sample; hypothesis checklist vs contingency — Result: PASS sample identity; exact transition certificate for contingency missing - inconclusive

Crossed: Bellman inference valid WRIT; strict instance LEAN. Remaining: exact T and rank decrease for contingency children; Lean check of rule.

Also leverage 9–10 outside top 15 by actionability ordering: C016 Residual11 audit E2 (leverage 10, blocked infra, premise), C039 separating-component exclusion (9), C040 StepOn spine hblock/hrep uniform generation (9).

## Cheap-test summary (all run)

- meeting_five T^5(3178+4608j)=298+432j, j<5000: PASS. Arm identities T^4(b0)=56+81j, T^4(9b0−1)=4526+6561j, j<5000: PASS. Arm residues mod 9 constant {2}/{8}: PASS.
- Async orbit meeting T^s(b)=T^t(9b−1), 2≤b<2000, s,t≤600: 1998/1998, max 151. Synchronous T^t(b)=T^t(9b−1): 1126/1998 — clue asynchrony/paid comparisons essential.
- Deep seam: 67 z<8192·200 with 8192|z, z≡2 mod 3: z/2<z and 1+6561z/8192<z integral: PASS clocks; adapter untested.
- Atlas arithmetic: 54·8=432, 6 coalesce, 54/1536=9/256 → 426/12288=71/2048, density factor 71/72: PASS arithmetic only.
- BC-F generic descent j=1000..2999 both arms ≤b(j)/196609 within 500: 2000/2000 worst 277 (paid-label membership not checked; seed COMP for survivors). Rank factor 1769481=9·196609 exact.
- Strict8 T^5 exact all 8: PASS. Gate-free parents 81044074/112396906 reach 1 in 231/73 steps: PASS orbit check.
- C4 fingerprint DP: min edges in 18-subset of K131+K74+K2+K2+13 isolates =1, density 1/153 exact; total edges 11218; s=17 bound 3,336,216 vs exact 38,776 ratio 86.04: PASS fingerprint, FAIL survivor-count transfer.
- Mersenne T^9(303+512t)=433+729t t<2000: PASS. PP-0008 identities k=1..4999: PASS. B(j)≡42 mod 64, 10 mod 16 all j: PASS (kills Lee/Nashida weakenings).
- First-below-self clock maxima odd n<2^k: 81 (k=10), 105 (14), 135 (18), 183 (20): uniform clock shape FAIL/clue. Cycle ratio min b for a=1,2,3,5,10,20: 2,4,5,8,16,32 PASS necessary.
- Census arithmetic: 180/222=30/37, 42/222=7/37, log10(2263/269)=0.925 vs clean slope 0.90: consistent clue, not uniform lemma.

## Kill list (exact reasons)

### Mechanism killed (exact obstruction)

- C022 Velazquez-cover-as-stated → atlas-classes: KILLED exact: every row c in {18..29}>16, class-wide map needs c<=16, formula non-integer at n=r0+65536 for all 1338; M18: dead in form not unfinished in data Test: FAIL exact obstruction c>16 all rows
- C023 uniform-clock-bound → all-survivors: KILLED shape: Sven uniformity is rule for every survivor not clock for every survivor; first-below clocks grow (81 at 2^10 to 183 at 2^20 sample maxima) Test: FAIL as uniform shape (growth witness trend; seed states uniform clock bound false)
- C024 Samotij-container-survivor-count → survivor-count-222: KILLED MB6: C1 empty 0 edges bound trivial binomial C(269,222)~10^52.93 ratio 1.0; survivors not independent set in any non-trivial graph here (C4 contains K131,K74); MB-FP built per-graph but counting theorem has not crossed Test: FAIL exact: density hypothesis false / wrong population
- C025 SWING-both-arm-relation → Q(b0)-recovery: KILLED narrow form stands 0/1/2 at D=16/24/32; one-arm saturation does not discharge; general two-sided form is separate conditional candidate C006 Test: FAIL narrow definition; bounded miss plus anchored definition - do not generalize kill to C006
- C026 Lee-protected-layer → Residual11-payment: KILLED: protected layer contains zero Residual11 parents (all parents even, Lee excludes even sources step one); exponent appears nowhere in PDFs, paper contradicts itself (1-rho)^2~0.0025 vs 1-rho^2 Test: FAIL exact congruence obstruction
- C027 Karadzhov-valuation-words → contingency-descents: KILLED zero residue: 0 violations in 1424 blocks on 222+18 and 13931 out-of-window; all 609 dangerous packets inside contingency-closed descents Test: FAIL exact - filter never binds
- C028 M3-least-origin-uniform → g1-closure: KILLED uniform: closes 1839 depth-8 live g=1 nodes n<2^20 but depth/meeting length grow without limit, g'=1 failure subclass density exactly 1/2 at every 2-adic depth Test: FAIL uniformity exact density obstruction; per-instance closure remains clue
- C029 Nashida-7-weakenings → Residual11-classes: KILLED: all 279 B satisfy B=10 mod16, B=42 mod64; every added class odd except 60 mod64 !=42; 0 of 7 weakenings, structural congruence failure Test: FAIL exact congruence
- C107 atlas-mod1536-clock → uniform-depth-claim: Uniform clock shape is false in general (Sven filter); class-depth bound at fixed modulus is finite-instance check, not survivor rule Test: FAIL as general shape; fixed-modulus bound would be rows/finite check
- C111 atlas-mod12288-clock → uniform-depth-claim: Uniform clock shape is false in general (Sven filter); class-depth bound at fixed modulus is finite-instance check, not survivor rule Test: FAIL as general shape; fixed-modulus bound would be rows/finite check
- C115 atlas-mod98304-clock → uniform-depth-claim: Uniform clock shape is false in general (Sven filter); class-depth bound at fixed modulus is finite-instance check, not survivor rule Test: FAIL as general shape; fixed-modulus bound would be rows/finite check
- C119 atlas-mod786432-clock → uniform-depth-claim: Uniform clock shape is false in general (Sven filter); class-depth bound at fixed modulus is finite-instance check, not survivor rule Test: FAIL as general shape; fixed-modulus bound would be rows/finite check
- C120 Markov-ChainA-mod512 → residual-concentration: Seed COMP: pi does not concentrate (family mass 1/126, 14% excess, pi(3178)=1/4032); exact mixing P^9=uniform, gap1; dynamics guide not proof dependency Test: FAIL exact non-concentration
- C123 Markov-spectral-mod512 → census-exponent-0.90: Seed verdict CONSTRAIN: chains do not explain 0.69/0.90 and do not contradict census; shared premise (same residue dynamics) not shared explanation Test: FAIL explanation claim; premise link only
- C124 Markov-ChainA-mod4096 → residual-concentration: Seed COMP: pi does not concentrate (family mass 1/126, 14% excess, pi(3178)=1/4032); exact mixing P^12=uniform, gap1; dynamics guide not proof dependency Test: FAIL exact non-concentration
- C127 Markov-spectral-mod4096 → census-exponent-0.90: Seed verdict CONSTRAIN: chains do not explain 0.69/0.90 and do not contradict census; shared premise (same residue dynamics) not shared explanation Test: FAIL explanation claim; premise link only
- C128 Markov-ChainA-mod4608 → residual-concentration: Seed COMP: pi does not concentrate (family mass 1/126, 14% excess, pi(3178)=1/4032); |lambda2|=1/2 gap1/2 mixing<=24; reversibilization lambda2=0.965114 gap0.035; dynamics guide not proof dependency Test: FAIL exact non-concentration
- C131 Markov-spectral-mod4608 → census-exponent-0.90: Seed verdict CONSTRAIN: chains do not explain 0.69/0.90 and do not contradict census; shared premise (same residue dynamics) not shared explanation Test: FAIL explanation claim; premise link only
- C132 container-C1-269 → survivor-count: MB-FP verdict: empty 0 edges, density fails every beta>0; survivors not independent set in non-trivial graph here, counting theorem has not crossed (clone plan not status) Test: FAIL exact density/population obstruction
- C133 fingerprint-C1-269 → independent-set-count: Corrected (b) reading per MB-FP (recoverable from (S0,A) alone false); empty 0 edges, density fails every beta>0; honest re-scope to independent-set counts, not survivors Test: FAIL/vacuous on empty or complete graph
- C134 container-C2-269 → survivor-count: MB-FP verdict: density 2.3e-05, 90% random 100-subsets edgeless; survivors not independent set in non-trivial graph here, counting theorem has not crossed (clone plan not status) Test: FAIL exact density/population obstruction
- C135 fingerprint-C2-269 → independent-set-count: Corrected (b) reading per MB-FP (recoverable from (S0,A) alone false); density 2.3e-05, 90% random 100-subsets edgeless; honest re-scope to independent-set counts, not survivors Test: FAIL/vacuous on empty or complete graph
- C136 container-C1-2263 → survivor-count: MB-FP verdict: empty 0 edges; survivors not independent set in non-trivial graph here, counting theorem has not crossed (clone plan not status) Test: FAIL exact density/population obstruction
- C137 fingerprint-C1-2263 → independent-set-count: Corrected (b) reading per MB-FP (recoverable from (S0,A) alone false); empty 0 edges; honest re-scope to independent-set counts, not survivors Test: FAIL/vacuous on empty or complete graph
- C140 container-C3-complete → survivor-count: MB-FP verdict: beta=1 R=2 but alpha=1 vacuous; survivors not independent set in non-trivial graph here, counting theorem has not crossed (clone plan not status) Test: FAIL exact density/population obstruction
- C141 fingerprint-C3-complete → independent-set-count: Corrected (b) reading per MB-FP (recoverable from (S0,A) alone false); beta=1 R=2 but alpha=1 vacuous; honest re-scope to independent-set counts, not survivors Test: FAIL/vacuous on empty or complete graph
- C145 deep-seam-case2 → paid-gate-adapter: Seed seam clocks 1+14 below z for 2^13|z, z=2 mod3; arm1 unpaid under z-scale rank, no mapped parent, adapter open; other residue cases test exact boundary of mechanism; adapter verdict: no uniform whole-class adapter, single universal template impossible, finite-atlas residual open (351 charts cover 50.99%) Test: FAIL boundary: clock integrality/residue condition not met as stated
- C146 deep-seam-case3 → paid-gate-adapter: Seed seam clocks 1+14 below z for 2^13|z, z=2 mod3; arm1 unpaid under z-scale rank, no mapped parent, adapter open; other residue cases test exact boundary of mechanism; adapter verdict: no uniform whole-class adapter, single universal template impossible, finite-atlas residual open (351 charts cover 50.99%) Test: FAIL boundary: clock integrality/residue condition not met as stated
- C147 deep-seam-case4 → paid-gate-adapter: Seed seam clocks 1+14 below z for 2^13|z, z=2 mod3; arm1 unpaid under z-scale rank, no mapped parent, adapter open; other residue cases test exact boundary of mechanism; adapter verdict: no uniform whole-class adapter, single universal template impossible, finite-atlas residual open (351 charts cover 50.99%) Test: FAIL boundary: clock integrality/residue condition not met as stated
- C168 Samotij-Lemma3.1-container → live-parent-count: Seed: C1 empty, density fails; fingerprint built but survivors not independent set Test: FAIL exact obstruction per seed
- C169 Samotij-Lemma3.2-dyadic → census-exponent: Seed: kink is window dropout, clean slope 0.90, no conflict-density penalty Test: FAIL exact obstruction per seed
- C175 Velazquez-r0-159-subclasses → refinement-cover: Seed: M18 reproduced r0=159 exactly within 1338/1338 uncoverable; Def-6.3 pre-report refinement only; computational replay, Lean pending Test: FAIL exact obstruction per seed
- C181 Lee-exponent-analogy → census-decay: Seed: protected layer zero Residual11 parents; exponent contradiction in paper; numeric closeness is premise coincidence not explanation Test: FAIL exact obstruction per seed

### Rows killed as bridges (batch value retained)

- C182–C196 paid47 certificates ×15: one case each, template is mechanism (C031), instances are batch; j=2800 build broken (sorryAx) gates Lean form.
- C197–C211 survivor contingency ×15: COMP closure per survivor, uniform rule is MB1 C001, census ≠ theorem.
- C212–C226 atlas426 classes ×15: per-class paid path, assembly rule is C002, arithmetic certificates not assembled.
- C227–C234 strict8 per-j: Adjacent certificate per family is row input, variant lemma C008 is mechanism.
- C235–C244 bridges106 ×10 (incl. 83 gate-free overlap, 84 miss): single-progression discharge, glue C007 is mechanism, 222 untouched.
- C245–C246 gate-free witnesses: rows, characterization would be mechanism.
- C247–C251 Velazquez per-parent witnesses ×5: M18 credit ruling — one mechanism credit (Lemma B theorem C021), not 1338 wins.

### Vacuous (trivial chart/identity/coincidence)

- C252–C261 trivial halving charts on 10 progressions: C2-0302 pattern 269/269 trivial, 0/269 refinements that matter.
- C262–C271 modulus relabelings mod 8…12288: identity restatement, no coalescence/payment.
- C272–C281 numeric coincidences (δ≈Lee exponent, densities, medians, fractions): shared premise ≠ shared explanation, no construction.
- C282–C290 search machinery (C2-0302, C1-0401 vacuous; C8-0304 policyOk gates machinery not Collatz; argmax-Q F2 P=0 in 6 moves; ranked-1000/bandit/meta-test): better search so far, not proof progress.
- C291–C300 degenerate graphs/renamings (C3 complete α=1, empty-graph fingerprint false, uniform π, reversibilization worse λ₂=0.965114, renaming S/V/b0, identity chart b→9b−1, census count): FAIL by Sven trivial-chart rule.

## Boundaries / do-not-duplicate

- Running burners own adapter/back-prop/M18/recursive-trace; rows pointing at those targets (C004 seam adapter, C021 Lemma B Lean, C031 j=2800 repair) state missing lemmas only, no duplicate attack.
- SWING unresolved: C006/C034 conditional on general two-sided definition; narrow both-arm kill C025 does not generalize. Reconciliation owed before either is promoted.
- Container: MB-FP built per-graph, MB6 stays PROPOSED; C009 blocker-group payment is candidate mechanism, C024 container survivor-count killed. Sidon counting theorem has not crossed.
- Cycle side parallel open (C012, cycle-word rows): StepOn half alone never claims Collatz. E2 audit C016 gates endpoint claim.
- No merges/PRs/external actions taken. Files: collatz.csv (300 rows + header), this notes file.

