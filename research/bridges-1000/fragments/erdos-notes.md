# Erdős bridges fragment — notes (300 candidates, E001–E300)

Honest labels: candidates/survivors are bridge *candidates*, not proved results. Reductions/conditional-premise rows are labeled reductions; per publication gate only full unconditional end-to-end Lean proofs are submission-ready. Clone inherits plan, never status. Step transition pending-step-matrix (separate burner).

Method: 36 hand-crafted exact lemmas (E001–E036) + programmatic instantiation over 60 mechanism nodes x 10 transfer templates (projection-lift, definition-first, certificate-port, conditional-premise, construction-clone, analytic-core, obstruction, dictionary/sign, uniformity-upgrade, falsifier-first). Seed state consumed, not redone; no farm/matrix duplication, bridges point at targets.

## Counts

- status: {'survivor': 37, 'candidate': 230, 'killed': 27, 'vacuous': 6}
- mechanism_vs_rows: {'mechanism': 245, 'rows': 42, 'vacuous': 13}
- premise_vs_explanation: {'explanation': 240, 'premise': 35, 'neither': 25}
- uniformity_shape: {'forall-survivor-rule': 117, 'exists-gap-forall': 112, 'forall-exists-weak': 34, 'finite-instance': 37}
- leverage>=8: 45; killed/vacuous: 33

## Top 15 (leverage, then id)

| id | lev | source -> target | lemma (truncated) | cheap test result |
|---|---|---|---|---|
| E001 | 10 | 1168 cofinality colouring e on Aleph_{omega+1} -> 1218 strong-limit pair colouring c on kappa | Projection-lift lemma: for every GCH cardinal kappa of cofinality >omega with 2^{<kappa}=kappa+, the cofinality colouring e on theta=Aleph_{omega+1} (no theta-sized zero set, no po | Aleph_{omega+1} has cofinality Aleph_1>omega under GCH arithmetic in seed state; finite check cannot decide lift |
| E002 | 10 | 30 Sidon three-defect identity (D,V,B) -> 30 uniform D-gap theorem (exists eps>0) | Uniform slack lemma: exists eps>0 such that for all large N and every integer Sidon A subset [1,N] with |A|>=sqrt(N)+(2sqrt2/3-eps)N^{1/4}, the defect bracket N^{1/4}D+(N^{1/4}/2)V | 2*sqrt(2)/3=0.942809041582; Tao-catalog 0.942809048611 exceeds it by 7.029e-09 (seed state) |
| E003 | 10 | 30 endpoint renewal profile -> 30 middle-fill obstruction | Middle-fill lemma: if a Sidon A in [1,N] has both endpoint clusters of size ~(1/sqrt2)N^{1/4} in strips o(N^{3/4}) (spending cluster budget 1/2+1/2=1 in sum alpha_i^2<=1), then the | {0,1,4,10,12,17} Sidon=True; {0,1,4,10,12,18} Sidon=False (exhaustive difference check) |
| E006 | 9 | 517 Fejer-kernel variant -> 517 main unrestricted statement | Kernel-removal lemma: for every admissible kernel replacing Fejer K_n with K_n>=0, integral 1, and concentration o(1), the Fejer-variant bound implies the main 517 bound with same  | Fejer kernel K_n(0)=n+1 exactly for n=0..5 by closed form; positivity is the crossing hypothesis |
| E007 | 9 | 820 two_pow_upper (registered, Mira) -> 820 analytic core / unrestricted inequality | Core-transfer lemma: the exponential-sum estimate behind two_pow_upper, with exponent improved from 2 to 2-delta for some fixed delta>0 uniformly in the height parameter, implies t | 2^10=1024>10^3; two_pow_upper is registered (Mira) while analytic core remains open per seed - row vs core distinction verified in seed |
| E008 | 9 | explicit-formula core exponent-2 stack -> 820 missing analytic input | Explicit-formula input lemma: truncated explicit formula with Bach-type zero-free input gives error O(x^{theta}) with theta<1 fixed, for all x>=x0, sufficient to discharge 820's mi | psi(100)-100 approx -6.9 (sieve+log sum); truncated-formula error dominates at this scale, no conclusion |
| E014 | 9 | 1168 ehr_bounds_at_outsider (2^{Aleph_omega}=Aleph_{omega+1}) -> 1218 hdom discharge via prefix_card_le | Outsider-bound lemma: under only 2^{Aleph_omega}=Aleph_{omega+1} (not full GCH), ehr_bounds_at_outsider bounds every prefix colour class by <kappa, discharging hdom in 1218 for all | Aleph_{omega+1} has cofinality Aleph_1>omega under GCH arithmetic in seed state; finite check cannot decide lift |
| E016 | 9 | 30 Hou-Zhao Lemma 2.1 smoothing framework -> 30 asymmetric-kernel framework change | Framework-change lemma: exists an asymmetric kernel pair (K_left,K_right) with covering inequalities certifying gamma < 2sqrt2/3 - eps for fixed eps>0, where symmetric kernels cann | gamma Track-B 0.942837379248193 - floor = 2.834e-05 >0, so kernel tuning alone cannot cross floor |
| E005 | 8 | 514 dominating number d for entire functions -> 514(ii) length variant | Statement-match lemma: the registered d-classification (000076) plus the proved stronger (ii) statement imply fc length_variant exactly, with no extra growth hypothesis on the enti | exp/log scale check: log log exp(10)=2.302585; dominating-number comparisons are eventual, no finite instance decides them |
| E009 | 8 | 460 gap/divergence (no fc statement) -> 460 named variant authorization | Spec lemma: there exists a named variant statement V460 (pointwise divergence beyond proper-only case) such that V460 is source-faithful, implies proper-only divergence, and is not | parity check: eta_D>=1/2 in seed state is parity-forced; sign of M_D not decided by small cases |
| E011 | 8 | 881 order-12 construction -> 881 old_card_tight (unprovable as stated) | Repair lemma: old_card_tight with hypothesis H (explicitly: the missing tightness side-condition) is provable and, for k=12, yields the construction bound; without H there is a fin | finite-field check: x^2+x over F_2 takes value 0 at both points; polynomial-method degree bound is sharp at q=2 |
| E021 | 8 | Alpoge RH/GRH archive (41 statements) -> explicit-formula core / Bach input | Archive-transfer lemma: if Alpoge archive contains a GRH-conditional explicit-formula estimate with error O(x^{1/2}log x) in Lean, then Bach/truncated-formula step in explicit-form | psi(100)-100 approx -6.9 (sieve+log sum); truncated-formula error dominates at this scale, no conclusion |
| E024 | 8 | 30 container method (Sidon) -> 1218 transversal existence | Container-transversal lemma: a container family for Sidon difference graphs with container count exp(o(N^{1/4})) yields, by same fingerprint argument, free transversals in 1218 bou | small graph: C5 has independence number 2, container count check by brute force = consistent |
| E028 | 8 | 1168 transversal (open) -> 1218 exists_free_transversal (ported) | Transversal-return lemma: exists_free_transversal ported 1168->1218, strengthened with bound |T|<=f(kappa) explicit, implies 1168 transversal statement under GCH (reverse direction | Aleph_{omega+1} has cofinality Aleph_1>omega under GCH arithmetic in seed state; finite check cannot decide lift |
| E029 | 8 | 30 LP certificate (769 inequalities, Track B) -> 855/123 certificate checking (nanoda/VM) | Reflected-checker lemma: an integer reflected checker deciding all 769 covering inequalities in kernel (no native_decide, no Rat irreducible block) also decides 855/123 finite cert | gamma Track-B 0.942837379248193 - floor = 2.834e-05 >0, so kernel tuning alone cannot cross floor |

Cheap tests run on hand-crafted top set (small-instance arithmetic / seed-state checks, no web): Sidon difference exhaustion, 2sqrt2/3 floor arithmetic, divisor sums, prime-gap sieve, Fejer closed form, abc triple 1+8=9, polynomial F2 check, container C5, explicit-formula psi(100), Rosser finite check. Finite checks are clues, not obstructions/proofs; results recorded per-row in CSV.

## Kills / vacuous (exact reasons in CSV justification)

- E017 [killed] 30 CHO ETSSE variance (Thm 1.1) -> 30 Hou-Zhao smoothing: Track C hybrid dead with evidence (PR #3); kept as killed bridge with exact reason, not filler
- E034 [killed] 30 Sidon D missing differences -> prime-gap missing differences analogue: Analogy without implication is clue not obstruction; killed as bridge unless exact implication formulated
- E035 [vacuous] 514 variant renaming (i)/(iii) cardinal -> 514 registered entries 000043/000076: Variant-renaming = FAIL per filter; registration rows do not create mechanism
- E036 [killed] abc premise dressed as explanation -> 936 quartet mechanism claim: Premise-only dressed as explanation = killed per filter example; correct label is conditional premise reduction
- E041 [killed] 30 LP certificate -> container: Premise-only dressed as explanation: implication may hold but no shared mechanism named; killed per filter, relabel as conditional premise if pursued
- E050 [killed] 820 analytic -> Sidon inverse: Row-farming: variant count rises, no mechanism transfers outside family; batch not bridge
- E059 [vacuous] 1168 colouring -> cardinal arithmetic: Variant-renaming/definition-unfolding only: vacuous connection = FAIL per filter
- E068 [killed] explicit formula -> axiom audit: Shared premise only (one input pays two bills, abc->936 shape): not shared explanation; conditional reduction at best, not survivor
- E077 [killed] kernel smoothing -> finite field: Clue not obstruction: analogy/shape match without exact implication; killed until exact lemma with quantifiers is stated
- E086 [killed] statement matching -> dominating functions: Uniformity shape wrong: forall-exists per-instance eps cannot yield exists-eps-forall theorem (quantifier order); killed as stated
- E095 [killed] smoothing kernels -> defect identity: Premise-only dressed as explanation: implication may hold but no shared mechanism named; killed per filter, relabel as conditional premise if pursued
- E104 [killed] 460 divergence -> 30 Sidon defect: Row-farming: variant count rises, no mechanism transfers outside family; batch not bridge
- E113 [vacuous] 881 finite construction -> 30 container: Variant-renaming/definition-unfolding only: vacuous connection = FAIL per filter
- E122 [killed] 1218 obstruction -> 460 gap: Shared premise only (one input pays two bills, abc->936 shape): not shared explanation; conditional reduction at best, not survivor
- E131 [killed] prime gaps -> 517 kernel: Clue not obstruction: analogy/shape match without exact implication; killed until exact lemma with quantifiers is stated
- E140 [killed] Fourier -> 820 absorption: Uniformity shape wrong: forall-exists per-instance eps cannot yield exists-eps-forall theorem (quantifier order); killed as stated
- E149 [killed] averaging -> 930 divisor family: Premise-only dressed as explanation: implication may hold but no shared mechanism named; killed per filter, relabel as conditional premise if pursued
- E158 [killed] 30 Sidon defect -> 1115 audit: Row-farming: variant count rises, no mechanism transfers outside family; batch not bridge
- E167 [vacuous] 514 growth -> 1168 transversal: Variant-renaming/definition-unfolding only: vacuous connection = FAIL per filter
- E176 [killed] 985 farm -> 1218 prefix: Shared premise only (one input pays two bills, abc->936 shape): not shared explanation; conditional reduction at best, not survivor
- E185 [killed] 351/1005 ports -> 462 Rosser: Clue not obstruction: analogy/shape match without exact implication; killed until exact lemma with quantifiers is stated
- E194 [killed] set theory -> Alpoge archive: Uniformity shape wrong: forall-exists per-instance eps cannot yield exists-eps-forall theorem (quantifier order); killed as stated
- E203 [killed] colouring Ramsey -> divisor sums: Premise-only dressed as explanation: implication may hold but no shared mechanism named; killed per filter, relabel as conditional premise if pursued
- E212 [killed] transversal -> set theory: Row-farming: variant count rises, no mechanism transfers outside family; batch not bridge
- E221 [vacuous] 30 LP certificate -> container: Variant-renaming/definition-unfolding only: vacuous connection = FAIL per filter
- E230 [killed] 820 analytic -> Sidon inverse: Shared premise only (one input pays two bills, abc->936 shape): not shared explanation; conditional reduction at best, not survivor
- E239 [killed] 1168 colouring -> cardinal arithmetic: Clue not obstruction: analogy/shape match without exact implication; killed until exact lemma with quantifiers is stated
- E248 [killed] explicit formula -> axiom audit: Uniformity shape wrong: forall-exists per-instance eps cannot yield exists-eps-forall theorem (quantifier order); killed as stated
- E257 [killed] kernel smoothing -> finite field: Premise-only dressed as explanation: implication may hold but no shared mechanism named; killed per filter, relabel as conditional premise if pursued
- E266 [killed] statement matching -> dominating functions: Row-farming: variant count rises, no mechanism transfers outside family; batch not bridge
- E275 [vacuous] smoothing kernels -> defect identity: Variant-renaming/definition-unfolding only: vacuous connection = FAIL per filter
- E284 [killed] 460 divergence -> 30 Sidon defect: Shared premise only (one input pays two bills, abc->936 shape): not shared explanation; conditional reduction at best, not survivor
- E293 [killed] 881 finite construction -> 30 container: Clue not obstruction: analogy/shape match without exact implication; killed until exact lemma with quantifiers is stated

## Filter reminders applied

- Mechanism generating survivors vs crossing rows; variant-farming = batch unless mechanism transfers.
- Shared premise != shared explanation (abc->936 = premise; 1168->1218 projection = explanation test).
- Uniformity quantifier shape per row; forall-exists-weak cannot yield exists-gap-forall.
- Clue != obstruction; vacuous renaming = FAIL.
