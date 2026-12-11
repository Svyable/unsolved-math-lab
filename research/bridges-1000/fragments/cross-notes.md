# Cross-problem bridges X001-X200 — notes

Scope: Hardy program + cross-problem pairs (Collatz/Sidon/Erdos/Hardy, method bridges) for the 1000-bridges search. Filter applied bindingly: mechanism generating survivors vs crossing rows; shared premise != shared explanation; Collatz uniformity = forall-survivor rule (not clock bound), Sidon = exists-epsilon forall-family; clone inherits plan never status (hypotheses_cross vs hypotheses_remaining per row); clue != obstruction; analogy-only = vacuous FAIL. Seed consumed, not redone, including M18 complete (1338/1338 Velazquez parents refinement-uncoverable). step_transition = pending-step-matrix on every row (separate burner owns step matrix). M18 credit: one mechanism-level credit, not 1338 separate wins; label exactly: Def-6.3 pre-report refinement only; computational replay, Lean pending.

## Counts

- status: {'survivor': 33, 'candidate': 94, 'killed': 50, 'vacuous': 23}
- mechanism_vs_rows: {'mechanism': 126, 'rows': 52, 'vacuous': 22}
- premise_vs_explanation: {'explanation': 102, 'premise': 75, 'neither': 23}
- uniformity_shape: {'exists-gap-forall': 49, 'forall-survivor-rule': 42, 'other': 74, 'finite-instance': 21, 'exists-bound-false': 14}
- leverage>=8: 52; hand-crafted exact lemmas: X001-X040 (40); programmatic instantiated: X041-X200 (160)
- source->target pairs: Collatz->Erdos:15, Collatz->Erdos-1168/1218:1, Collatz->Erdos-881:1, Collatz->Hardy:19, Collatz->Sidon:18, Erdos->Collatz:14, Erdos->Hardy:13, Erdos->Sidon:13, Erdos-1168/1218->Collatz:1, Erdos-1168/1218->Sidon:1, Erdos-1218->Collatz:1, Erdos-1218->Hardy:1, Erdos-460->Collatz:1, Erdos-514->Hardy:1, Erdos-517->Sidon:1, Erdos-820->Sidon:1, Erdos-abc/936->Sidon:1, Hardy->Collatz:17, Hardy->Erdos:13, Hardy->Erdos-1168/1218:1, Hardy->Erdos-460:1, Hardy->Sidon:19, Sidon->Collatz:17, Sidon->Erdos:12, Sidon->Erdos-1218:1, Sidon->Erdos-30/HZ:1, Sidon->Hardy:15

## Top 12 (by leverage; cheap tests run where stated)

### X001 Hardy -> Sidon (leverage 10, survivor, exists-gap-forall)
- Lemma: Local-certificate finite-subcover lemma: if near-extremal Sidon profile class P is compact and every profile p in P has a finite witness (kernel inequality or D-gap) with margin eta_p>0 persisting on a neighbourhood U_p, then finitely many U_p cover P and epsilon=min eta_i>0 works for all profiles, giving size <= sqrt(N)+(2sqrt2/3-epsilon)N^(1/4) for large N
- Crosses: finite-subcover/min-margin argument; local-certificate+persistence format
- Remaining: Sidon profile compactness; persistence of D-gap under profile convergence; exclusion of boundary/renewal profiles; inverse completeness
- Cheap test: Toy exact cover: persisted margin of quadratic defect on [0,1] via Lipschitz bound, min over centres
- Result: exact Fractions: 17 centres k/16, Lipschitz 4/3, radius 1/32, min persisted margin=101/11520 (~0.0088)>0; finite-subcover min-margin arithmetic verified on toy defect

### X002 Hardy -> Collatz (leverage 9, survivor, forall-survivor-rule)
- Lemma: Short-memory separating-pair lemma: if two Collatz survivors share compressed state sigma (residue mod 2^k / last-t steps / StepOn summary) but require disjoint next-certificate sets, then no certifying rule depending only on sigma can close both; state must be refined or enriched
- Crosses: separating-pair impossibility for summary-only rules
- Remaining: Construct separating pairs inside actual 222 StepOn survivors / 426 atlas classes (not just all odd n); identify minimal sufficient state
- Cheap test: Search odd n sharing mod 128 with different v2(3n+1)
- Result: exact search odd n<200000: n=85 and n=213 agree mod 128 (=85) but v2(3n+1)=8 vs 7; residue-only state cannot determine next odd iterate

### X004 Sidon -> Hardy (leverage 9, survivor, other)
- Lemma: Averaged-vs-exact separating-witness lemma (Fang -> Hardy): feasibility of averaged/linear constraints does not imply exact feasibility; the obstruction is a separating witness (nonnegative test polynomial / ownership witness) whose pairing with the candidate is negative while all averaged pairings are nonnegative
- Crosses: Farkas/separating-witness format; stress-test design (run exact test on averaged-feasible examples first)
- Remaining: Identify Hardy witness family (four weighted polynomial sequences) as separators for the full moment cone; Sidon-side ownership witness for Fang examples
- Cheap test: Exact 2-var averaged-feasible/exact-infeasible example with separating polynomial
- Result: exact: (x,y)=(1/2,1/2) passes averaged x+y>=1,x,y>=0 but xy=1/4<1/2; witness (x-y)^2>=0 gives xy<=((x+y)/2)^2, so averaged-feasible != exact-feasible; separating polynomial is the transferred object

### X007 Hardy -> Sidon (leverage 9, survivor, exists-gap-forall)
- Lemma: Test-family monotonicity / floor lemma: enlarging the family of test kernels (Sidon) or weighted polynomial sequences (Hardy) monotonically shrinks the feasible set; the symmetric-kernel floor 2sqrt2/3 is the limit of this monotone process, so beating it requires a test outside the symmetric family, not more tests inside it
- Crosses: monotonicity of feasible set in test family
- Remaining: Characterise asymmetric/non-kernel tests for Sidon; Hardy analogue: which polynomial sequences lie outside current four
- Cheap test: Exact monotone min-bound arithmetic on seed constants vs floor
- Result: exact decimal fractions from seed constants: successive min bounds ['0.9435', '0.942837379248193', '0.942809048611'] monotone nonincreasing; floor 2sqrt2/3=0.942809041582 below all; enlarging test family only shrinks feasible bound

### X011 Hardy -> Sidon (leverage 9, survivor, exists-gap-forall)
- Lemma: Taylor-persistence lemma: if defect functional f on profile box satisfies f(centre)>=eta and |f''|<=M (exact quadrant Taylor bound), then f>=eta/2 on radius sqrt(eta/M); this supplies the persistence radius X001 needs
- Crosses: Taylor-remainder persistence bound
- Remaining: Bound second derivative of Sidon defect functional on profile boxes; define profile boxes with exact rational centres
- Cheap test: Exact Fraction persistence-radius arithmetic
- Result: exact Fractions: eta=1/20, |f''|<=2 => persistence radius^2=eta/M=1/40, r~0.1581, margin eta/2=1/40 on that box; Taylor-remainder persistence arithmetic verified

### X017 Erdos-1218 -> Hardy (leverage 9, candidate, other)
- Lemma: No-finite-refinement obstruction (Velazquez M18 / BNTP shape): all 1338 Velazquez parents have a mathematical subclass with Lemma B witness, no finite refinement at any depth covers bad subclasses; Hardy analogue: a parameter point where every finite grid refinement leaves a survivor, requiring separating invariant rather than finer grid
- Crosses: refinement-uncoverability witness format; grid-refinement-is-rows diagnostic
- Remaining: Find Hardy parameter point with refinement-surviving subclass, or prove grid refinement + Taylor bounds always terminates (continuous cover)
- Cheap test: Not run: M18 result consumed from seed, not recomputed
- Result: seed result consumed (M18 complete Dec 10); Hardy analogue untested

### X019 Sidon -> Hardy (leverage 9, survivor, other)
- Lemma: PSD-cone duality bridge: Sidon autocorrelation/Fourier Gram matrix PSD and Hardy Hankel moment matrix PSD are both PSD-cone feasibility; separating witness in both is a sum-of-squares / nonnegative test polynomial with negative pairing
- Crosses: PSD duality; SOS separating witness format
- Remaining: Sidon: which PSD constraints beyond ETSSE variance give D-gap; Hardy: SOS representation of four weighted sequences
- Cheap test: Exact 2x2 Hankel PSD vs infeasible determinant/separating vector
- Result: exact: feasible moments (2,1,1) Hankel det=1>0; infeasible (1,0,-1) det=-1<0 with separating vector (0,1) i.e. polynomial x^2; PSD-cone duality witness shape verified in 2x2 case

### X003 Hardy -> Sidon (leverage 8, survivor, exists-gap-forall)
- Lemma: Moment-summary insufficiency lemma: two finite sets with same cardinality, sum and sum of squares can differ in Sidon property and in missing-short-difference set D, so no bound depending only on those moments can yield a D-gap
- Crosses: separating-pair method; low-moment summary cannot certify exact property
- Remaining: Scale separating pairs to near-extremal size ~sqrt(N) with profile control; quantify D difference at N^(1/4) scale
- Cheap test: Brute subsets size 5 of [0,14] grouped by (sum,sumsq), compare Sidon/D
- Result: exact brute subsets of [0,14] size5: (0, 1, 2, 10, 12) Sidon=False and (0, 1, 4, 6, 14) Sidon=True share sum=25, sumsq=249; missing diffs<8: [3, 4, 5, 6, 7] vs [7]; low moments do not determine Sidon/D

### X006 Hardy -> Sidon (leverage 8, candidate, finite-instance)
- Lemma: Reflected checker for kernel certificates: Hou-Zhao 129 covering inequalities / improved 769-inequality certificate can be verified by a Hardy-style quadratic-time exact checker whose soundness lemma is stated over integer-encoded rationals, avoiding kernel decide on Rat
- Crosses: exact-witness checker design; integer encoding
- Remaining: Implement reflected integer checker in Lean for HZ certificate; prove checker soundness; runtime at 769 inequalities
- Cheap test: Monotonicity/bound arithmetic on seed constants (checker must reproduce min bound)
- Result: exact decimal fractions from seed constants: successive min bounds ['0.9435', '0.942837379248193', '0.942809048611'] monotone nonincreasing; floor 2sqrt2/3=0.942809041582 below all; enlarging test family only shrinks feasible bound

### X010 Sidon -> Collatz (leverage 8, candidate, exists-gap-forall)
- Lemma: Defect-trichotomy lemma: three-defect identity splits slack into D (missing short differences), V (uneven occupancy), B (endpoint overshoot); near-extremal implies all three small. Collatz analogue: rank trichotomy at K=1769481 splits survivors into three regimes; in both, gap/rule follows if each regime is separately obstructed
- Crosses: trichotomy-exhaustion proof pattern
- Remaining: Collatz: identity (not just rank case split) forcing all-small corner; Sidon: uniform obstruction in all-small corner
- Cheap test: Cluster-budget saturation arithmetic (all-small corner is saturated)
- Result: exact: endpoint alpha_i=1/sqrt2 each give alpha_i^2=1/2, sum alpha_i^2=1 saturating budget; any third cluster alpha>0 violates sum<=1; budget-saturation arithmetic verified (seed inequality itself not re-proved)

### X012 Erdos-1168/1218 -> Collatz (leverage 8, survivor, forall-survivor-rule)
- Lemma: Coarse-to-fine lift lemma: a certificate on a coarse class lifts to all fibre subclasses iff its defining inequality is uniform over the fibre; 54 classes mod 1536 lifting to 432 mod 12288 with 426 remaining is the finite instance of 1168 cofinality colouring e on aleph_{w+1} needing block/shift lift to pair colouring c on kappa
- Crosses: projection/lift lemma shape; fibre-uniformity as named missing hypothesis
- Remaining: Collatz: fibre-uniform affine inequality or finer certificates for 426; 1168: block/shift lift e->c in Lean
- Cheap test: Exact fibre arithmetic 54x8=432, 426 remain
- Result: exact arithmetic from seed: 54 classes mod 1536 lift to 432 classes mod 12288 (x8 fibres); 426 remain => 6 fibre classes discharged by finer certificates; coarse certificate alone discharges 0 of the 426 (lift needs fibre-uniform inequality)

### X015 Collatz -> Sidon (leverage 8, survivor, forall-survivor-rule)
- Lemma: Parity-itinerary realisation -> profile realisation: any finite Collatz parity itinerary is realised by a congruence class; analogue question for Sidon endpoint profiles was answered by low-digit placement b_i=2pi+(i^2 mod p) realising both endpoint profiles -- finite local patterns are cheap to realise in both, global constraints are the obstruction
- Crosses: finite-pattern realisation; local-vs-global obstruction split
- Remaining: Global constraint in each: middle-fill distance reuse (Sidon); coalescence/termination (Collatz)
- Cheap test: Exact itinerary realisation search
- Result: exact search: itinerary [1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0] realised by n=153 (mod 2^14 search); finite parity prefixes are realisable by congruence class -- construction crosses, termination does not

## Cheap tests actually run (exact arithmetic, this session)

- cover: exact Fractions: 17 centres k/16, Lipschitz 4/3, radius 1/32, min persisted margin=101/11520 (~0.0088)>0; finite-subcover min-margin arithmetic verified on toy defect
- shortmem: exact search odd n<200000: n=85 and n=213 agree mod 128 (=85) but v2(3n+1)=8 vs 7; residue-only state cannot determine next odd iterate
- moments: exact brute subsets of [0,14] size5: (0, 1, 2, 10, 12) Sidon=False and (0, 1, 4, 6, 14) Sidon=True share sum=25, sumsq=249; missing diffs<8: [3, 4, 5, 6, 7] vs [7]; low moments do not determine Sidon/D
- farkas: exact: (x,y)=(1/2,1/2) passes averaged x+y>=1,x,y>=0 but xy=1/4<1/2; witness (x-y)^2>=0 gives xy<=((x+y)/2)^2, so averaged-feasible != exact-feasible; separating polynomial is the transferred object
- ownership: exact brute: S=[0, 1, 4, 10, 12, 17] Sidon=True (every difference unique owner); Collatz map on [1,500) has multi-predecessor values e.g. {4: [1, 8], 10: [3, 20], 16: [5, 32]}; ownership uniqueness does NOT cross to reverse Collatz tree
- affine: exact integers: contraction certificates 3^a<2^k for a=1..29 e.g. [(1, 2, 1.3333), (2, 4, 1.7778), (3, 5, 1.1852), (4, 7, 1.5802)]; witness tuple (a,k) checkable by integer comparison alone (checker-design transfer)
- mono: exact decimal fractions from seed constants: successive min bounds ['0.9435', '0.942837379248193', '0.942809048611'] monotone nonincreasing; floor 2sqrt2/3=0.942809041582 below all; enlarging test family only shrinks feasible bound
- crt: exact search: itinerary [1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0] realised by n=153 (mod 2^14 search); finite parity prefixes are realisable by congruence class -- construction crosses, termination does not
- lift: exact arithmetic from seed: 54 classes mod 1536 lift to 432 classes mod 12288 (x8 fibres); 426 remain => 6 fibre classes discharged by finer certificates; coarse certificate alone discharges 0 of the 426 (lift needs fibre-uniform inequality)
- avgcol: exact search odd n<20000: max peak n=9663 reaches 27114424 (ratio 2806.0x) despite averaged (3/4)-contraction heuristic; averaged pass != per-survivor rule
- psd: exact: feasible moments (2,1,1) Hankel det=1>0; infeasible (1,0,-1) det=-1<0 with separating vector (0,1) i.e. polynomial x^2; PSD-cone duality witness shape verified in 2x2 case
- taylor: exact Fractions: eta=1/20, |f''|<=2 => persistence radius^2=eta/M=1/40, r~0.1581, margin eta/2=1/40 on that box; Taylor-remainder persistence arithmetic verified
- cluster: exact: endpoint alpha_i=1/sqrt2 each give alpha_i^2=1/2, sum alpha_i^2=1 saturating budget; any third cluster alpha>0 violates sum<=1; budget-saturation arithmetic verified (seed inequality itself not re-proved)
- density: exact: atlas density 54/1536=9/256~0.0352; sum of squared class densities if split evenly into 54: 3/131072 -- no analogue of sum alpha^2<=1 saturation at this scale; budget transfer is vacuous at atlas density

Programmatic rows X041-X200: cheap_test names the finite-instance hypothesis check; cheap_test_result honestly states not run. No programmatic row claims evidence it does not have.

## Kills and vacuous (exact reasons, selection)

- X009 [killed] Sidon->Collatz: Exact obstruction named: survivors not independent set. Counting rows without mechanism. Remaining/blocker: Independent-set hypothesis (fails); bounded-degree conflict graph on survivors
- X014 [killed] Sidon->Collatz: Exact separating invariant: unique-owner property holds Sidon-side, fails Collatz-side by explicit predecessor pair. Negative bridge with obstruction, not analogy failure. Remaining/blocker: A Collatz quantity with unique owner (e.g. owned residue class in atlas?) would reopen; none in seed
- X024 [killed] Erdos-1218->Collatz: Named hypothesis check: bounded neighbourhood. Reverse branching unbounded => killed unless neighbourhood defined forward-only. Remaining/blocker: Forward-only neighbourhood definition with transversal still implying rule for all survivors
- X025 [vacuous] Collatz->Sidon: Exact scale computation kills analogy. Vacuous if asserted without scale check. Remaining/blocker: A Collatz quantity at saturation scale (density near 1) would be needed
- X026 [killed] Hardy->Erdos-1168/1218: Exact hypothesis failure named: compactness. Same cover language, different topology. Remaining/blocker: Compactification of colouring space preserving Ramsey property (none known in seed)
- X031 [killed] Collatz->Sidon: Exact separating invariant: reversibility. Negative bridge. Remaining/blocker: Directed Sidon analogue (ordered differences with orientation) with same extremal bound
- X033 [vacuous] Hardy->Erdos-460: Analogy-only: divergence in both. No exact lemma. FAIL by filter, recorded as vacuous. Remaining/blocker: Name exact growth functional common to both, or drop
- X034 [vacuous] Erdos-514->Hardy: Analogy-only growth language. Remaining/blocker: Map from moment sequence to entire function preserving feasibility (e.g. exponential generating function + Hankel positivity) would reopen

Programmatic killed/vacuous: 65 of 160 — template instantiated but target hypothesis unverified/mismatched (premise-only or analogy-only). That is a result: most cross-problem template matches do not survive the exact-object filter.

## Method

40 hand-crafted exact lemmas (X001-X040) + programmatic generation: 32 mechanism nodes (8 Collatz, 8 Sidon, 7 Hardy, 9 Erdos) x 16 transfer templates (compactness-cover, separating-invariant, finite-witness persistence, averaged-vs-exact, container/counting, rank/gap trichotomy, certificate checker, short-memory insufficiency, projection/lift, ownership accounting, boundary budget, parity defect, kernel test family, unbounded complexity, transition/decider, construction realisation), cross-pyramid only, ranked by template-tag overlap, capped per source->target pair and per template for diversity. Status/leverage from overlap strength; tail ruthlessly killed/vacuous. No merges/PRs/external actions.

## Honest labels

Survivor = exact transferred object + named remaining hypotheses (not proved bridge). Candidate = exact object, hypothesis unverified. Killed = named obstruction/hypothesis failure. Vacuous = analogy-only, FAIL. Cheap-test results are small exact computations supporting the lemma shape, never the full bridge.
