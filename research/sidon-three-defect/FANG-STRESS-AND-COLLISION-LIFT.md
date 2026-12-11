# Fang stress controls: reject local ownership as a sufficient discriminator

2026-12-10. Target unchanged: an absolute epsilon>0 with h(N)<=sqrt(N)+(2sqrt(2)/3-epsilon)N^(1/4) eventually. Neither a finite grid improvement nor a nonattainment result for a single HZ certificate counts. This is an adversarial test of proposed ownership constraints, not an improvement to the upper bound.

## Provenance and scope

MathLab / Chengyi Fang (research sponsor), Difference constraints, rigidity, and windows for finite Sidon sets, Hexagon 2612.01079v1 (2026-12-10, 30 pages), https://hexagonmath.org/2612.01079v1 ; PDF https://hexagonmath.org/pdf/2612.01079v1 ; release https://github.com/F1Justin/MathLab/releases/tag/erdos-30-v1.0.0 . Source-inspected sections 2, 2.1--2.3 including printed equations 2.1--2.6. The deposit reports primarily AI-generated text and no human understanding; no independent validation of its entire proof chain is asserted. Our finite tests use the exact sampling rules, not its asymptotic theorem as a black box.

## 1. Two exact averaged laws

Translate to [0,N-1]. Law A uses the short exact subfamily following Theorem 2.1, m=2: two blocks of length 5, choose two distinct sites in each uniformly. This gives 100 equally weighted outcomes, 66 non-Sidon, 40 with a 3-term AP, total collision statistic 108. The expectation of R(d) is exactly 1-d/25 for 1<=d<=5, and 4(10-d)/25 for 5<=d<10. Thus all averaged caps hold.

Law B is a small finite instance of the affine-column sampling mechanism of Theorem 2.3, NOT an instance of its asymptotic sphere-size assertion. Take b=2, p=29, N=58, K=8, column set C={0,1,3,4,9,10,12,13} in F_29. It is 3-AP-free modulo 29 (direct exhaustive check). Uniformly choose an affine permutation with nonzero slope, then a uniformly chosen 4-subset of the eight images for row zero; put the other four in row one. The law has 29*28*70=56840 equally weighted outcomes, retaining possible duplicates across choices. Each column is used only once. Projection modulo 29 rules out integer 3-APs. It does not rule out arbitrary four-point coincidences or the full growing-weight property of Fang's asymptotic construction.

The same-row joint inclusion probability is 12/812, different-row/different-column probability 16/812, and same-column/different-row probability 0. The replay exhaustively checks the resulting exact histogram averages at every positive distance. Maximum expected R is 688/812=172/203. Every outcome is non-Sidon; total collision statistic 439488. The cardinality is above sqrt(58), but this finite example does not approximate the target saturation profile or demonstrate any asymptotic obstruction at coefficient 2sqrt(2)/3.

## 2. Ownership discriminator: negative result

Use precisely this finite local test on a pair of symmetric endpoint strips [0,w] and [N-1-w,N-1]:
- the two internal-difference lists combined are injective;
- the seam-complement list C is injective;
- 2|C minus I| >= K_shell^2-(l-r)^2, with positive half-unit shifted offsets and maximum dyadic shell mass;
- for every d in C the actual global positive-difference histogram satisfies R(d)<=1.

The last clause ensures unique owners when they exist; absence is allowed. This is a necessary local test, not the full Sidon condition, not an actual cover-zero predicate, and not the entire all-scale ownership theory. At w=14 in law B, 33136 outcomes have at least two endpoint marks on each side, 18428 pass the first three clauses and 9856 pass all four. Thus the nontrivial fixed-strip test has false positives even without 3-APs. None of those 9856 passes all symmetric widths in this particular law. Law A has only five eligible outcomes at w=2, none passes. Do not use the latter vacuous-small success as positive evidence for discrimination.

A separate exact counterexample to the all-width version of this test is A={0,2,5,7,13}, N=14: no 3-APs, but R(2)=R(5)=2. It passes all seven admissible integer symmetric widths 0<=w<=6. At w=6, l=3,r=2, I={2,3,5,6}, C={1,3,6,7,9,12}, shell mass 1, escape count 4. No claim about arbitrary translated cuts or the full collection of path-rigidity constraints. This control is not drawn from the two averaged laws above.

The replay fang-averaged-stress.cjs was independently executed in the tool isolate and on the connected Mac from the committed source (exit 0); its exact formulas and assertions are checked. FangStress.lean contains a candidate decidable certificate of the all-width example and elementary per-bin identities, with a dedicated pinned CI workflow. Do not call it certified until successful kernel and axiom receipts are observed.

## 3. Fang moment versus our renormalized defect

For an individual Sidon set, let H(d)=1_(R(d)=0). Our D_N (RENORMALIZED-DIFFERENCE-DEFECT.md) is the weighted/scaled measure of exactly these holes. Fang's Theorem 2.4 uses the squared positions of the first floor(k/2) holes on the progression qh; it is not an independent defect for q=1. The residue-class decomposition, variance V_q and restriction to multiples for q>1 retain information our uncolored D_N forgets.

Condition on the earlier written inverse and all-scale reconstruction (including OWNERSHIP-ESCAPE-DICHOTOMY.md): missing positive differences on scale t=d/M, normalized by sqrt(N), tend vaguely to U(t-1)dt, M~sqrt(2)N^(3/4), U zero below 0. The first floor(k/2) holes consequently have limiting quantile t*=1+log(3/2), since on [1,2), U(t-1)=exp(t-1). This quantile is interior and the density positive; convergence of first-half mass and truncated second moment follows by squeezing the quantile between fixed nearby points and vague convergence on compact intervals. Therefore

  sum_(i<=floor(k/2)) h_i^2 / N^2
      -> 2 int_1^t* t^2 exp(t-1) dt
       = 1+3 log(3/2)^2

for q=1. Substitution into Fang 2.4 yields asymptotic upper coefficient 4/3^(3/4)*(1+3 log(3/2)^2)^(1/4) = 1.939764343..., above the benchmark 0.94280904158... . This is a compatibility check, not a new upper bound. For any q>=1, the first m missing actual distances d_i=qh_i are a subset of all holes, so q^3 sum h_i^2=q sum d_i^2 >= q times the corresponding q=1 sum. No choice of q in the stated scalar moment bound alone can beat this conditional q=1 value. The stronger residue-variance inequality (2.5) is not disposed of by this comparison; its possible extra leverage must be analyzed independently.

## 4. Definition-first correction: collision-lifted defect

For arbitrary (not assumed Sidon) sets define nonnegative per-bin charges

  H(d)=(1-R(d))_+,  E(d)=(R(d)-1)_+,
  1-R(d)=H(d)-E(d).

The Sidon condition is exactly E(d)=0 for every positive d. The total multiplicity in a bin is R(d)+H(d)=1+E(d). Under averaging, the cap E_law[R(d)]<=1 says only E_law[E(d)]<=E_law[H(d)]. Even equality of the signed deficit can hide positive missing and repeated charges (the two equally weighted histogram values 0 and 2 illustrate cancellation at the level of one bin, not an asserted globally realizable law by themselves). For true Sidon sequences E identically zero, so the existing unsigned missing-distance reconstruction remains valid under its stated hypotheses. For relaxed profile candidates, a signed reconstruction is not enough to identify the positive charge.

Define the collision-lifted ownership profile as the joint record of nonnegative missing and excess measures and the location-tagged owner occurrences, not just the signed difference or existence of a selected owner. A proposed profile-class gap must be tested against this lift. If a cover-zero condition can be satisfied by the above non-Sidon controls, reject that condition as a standalone realization test. If it rejects them merely because it includes full global difference uniqueness, that is valid but does not yet give a positive quantitative gap at saturation. The next mathematical lemma is an actual compactness/stability obstruction to the simultaneous saturated marginals AND zero excess. The present finite controls do not prove the full cover program incapable of this, nor yield an epsilon; they falsify the precise local surrogate above.

No changes to Collatz. No Palomar submission, no novelty or priority claim.

## 5. Certification receipt

Pinned GitHub Actions run https://github.com/Svyable/unsolved-math-lab/actions/runs/48700630513 at e046056028ade40e12a89d60fc2746936510d540, job 149699011358: finite replay, Lean 4.33.1 build and all seven named transitive axiom audits passed. Logs inspected. Five declarations axiom-free (cancellation_control, control_not_sidon, control_ap_free, all_symmetric_strips_pass, nonvacuous_strip); bin_balance uses propext/Quot.sound; zero_excess_iff uses propext/Classical.choice/Quot.sound. No sorryAx or nonstandard axioms. This certifies the finite counterexample and bin identities, not Fang's analytic theorem, the written all-scale reconstruction, or the conjecture-level gap. Independent Mac replay of the JavaScript succeeded; local Lean process had not returned at final inspection, so the kernel receipt is from Linux CI only.
