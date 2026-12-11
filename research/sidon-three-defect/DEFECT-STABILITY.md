# Cyclic defect stability under subcritical Singer edits

DRAFT — written derivation + exact replay (see §8). Follows the PR #33 /
PR #38 pattern: written derivation + exact replay, NO Lean certification
claimed, no improved Erdős #30 bound asserted, no novelty claim. Status
per repo house rules: proof sketch, not a formal proof. Burner (b).

## 0. Role in the attack (re-scope, Dec 10)

The direct HZ comparison route is CLOSED by an exact identity (PR #40,
`RENEWAL-GAP-IDENTITY.md`, commit `4b03aaf`): E + 2C = b − 2ρ/3, hence
√(a/b)(E+2C) = √(ab) − 2√2/3 exactly — the HZ endpoint penalties account
for the entire available gap, so no defect constant can come from the
direct HZ comparison. The new P0 is intrinsic renewal-profile
realizability. The edit-stability bound in this note REMAINS OPEN as
supporting work — but the constant it feeds will come from the
realizability obstruction, not the direct comparison. This note does not
claim a defect constant and does not feed the closed route.

What this note does: it pins the exact quantitative behaviour of the
normalized cyclic defect Δ_H(B) = Defect_H(B)/(mH) for Singer repairs
within the subcritical edit budget. The outcome is twofold, and both
halves are results:

- **Unconditional (Theorem 1):** a variance bound Δ_H(B) ≤ 2k/√m +
  2k²/m in the edit count k. It gives stability (Δ_H = o(1)) only for
  k = o(√m) = o(N^{1/4}) — a regime DISJOINT from the saturation regime
  (k ≥ (1/16−o(1))m forced by PR #33, ι ≥ (√2−1−o(1))N^{1/4} insertions
  forced by SINGER-STRIP). The unconditional bound does not feed the
  reduction. This mismatch is stated exactly in §2.
- **Conditional (Theorem 2):** assuming the Uniform Insertion-Cost Lemma
  (§5, open), stability holds in the strongest form: every subcritical
  repair has Δ_H(B) = 0 exactly (no subcritical repair differs from the
  core at all). The computation (§4) supports the lemma at q ≤ 61 — the
  true insertion cost averages ~0.22m uniformly in position (~3.5×
  PR #33's endpoint constant), with minima 0.071–0.145m across q, all
  above 1/16, and NO middle discount — but does not prove it.

No counterexample to stability was found: the cheap-middle-cluster
bottling (§4) came back empty at every tested q. That is evidence for
stability, not a proof of it; the gap is named exactly in §5.

## 1. Definitions pinned

### 1.1 Defect (confirmed against CYCLIC-DEFECTS.md §§1, 3, 5)

Fix v odd. For a linear Sidon set B ⊂ [0, v−1] and 1 ≤ d ≤ (v−1)/2,

    r_B(d) = 1_{d ∈ B−B} + 1_{v−d ∈ B−B},

where B−B is the set of POSITIVE INTEGER differences {b−a : b>a in B}
read in [0, v−1]. This reading is load-bearing (CYCLIC-DEFECTS.md §1):
with modular differences r_B(d) ∈ {0,2} always and the counting identity
fails. Each cyclic class {d, v−d} is Missing (r=0), Perfect (r=1), or
Duplicated (r=2). Z_B counts missing classes, P_B duplicated classes.

Working definition (CONFIRMED — it is exactly the defect term of the
generalized window variance, CYCLIC-DEFECTS.md §3):

    Defect_H(B) = Σ_{d=1}^{H−1} (H−d)(r_B(d) − 1),
    Δ_H(B)      = Defect_H(B) / (mH),   m = |B|.

No correction is needed: the definition does not count Z_B or P_B
directly (those are unweighted class counts; Defect_H is the
(H−d)-weighted form that appears in the variance identity), and it uses
the same window H as the variance identity. The variance identity at the
matched modulus v = m(m−1)+1 (CYCLIC-DEFECTS.md §3, replay-verified) is

    Σ_c (X_c − mH/v)² = (m−1)H(1−H/v) + 2·Defect_H(B),

so that 2·Defect_H(B) is exactly the variance excess over the perfect
core's baseline (m−1)H(1−H/v). For a perfect core D, r_D ≡ 1 and
Defect_H(D) = 0 exactly. For non-cardinality-preserving B (|B| = m' ≠ m)
the identity carries the correction term H²[1 − (m'²−m'+1)/v]
(replay-verified in 704/704 cases); the stability theorems below are
stated at matched cardinality |B| = m unless noted, and §5 notes the
extension.

Counting identity (CYCLIC-DEFECTS.md §2): for Sidon B,
Z_B − P_B = (v−1)/2 − C(|B|,2); at the matched modulus with |B| = m,
Z_B = P_B.

### 1.2 Edit budget (pinned exactly)

Ambient data: a Singer perfect difference set D ⊂ Z/v, v = q²+q+1,
m = |D| = q+1, so v = m(m−1)+1 (matched modulus). A cut is a
linearization φ(x) = (ux+b) mod v, u a unit mod v; all bounds below are
uniform over cuts and multipliers (PR #33 §2 equidistribution; the
computation uses trace cores, one per q, plus affine-image spot checks,
§4).

A **Singer repair** is B = (D ∖ K) ∪ I with K ⊆ D deleted core points,
I ∩ D = ∅ inserted points, B Sidon (linear, integer differences), and
|B| = m (cardinality-preserving: |K| = |I| = k). The **edit budget** is
the deletion count k. The regime is:

- **Subcritical budget:** k ≤ (1/16 − o(1))·m. The constant 1/16 is
  PR #33's threshold: inserting even ONE endpoint mark (a mark at
  normalized position t = x/v → 0 or 1) forces k ≥ (1/16 − o(1))m
  (`SINGER-ENDPOINT-DELETION.md` §2, commit `2a994e7`). "Subcritical"
  means strictly below what endpoint insertion forces. PR #33's bound is
  position-dependent,
      k/m ≥ max(0, 1/16 − min(t, 1−t)/4) − o(1),
  macroscopic at the endpoints and VACUOUS in the middle (t ∈ [1/4, 3/4]);
  PR #33 states explicitly that no claim is made that 1/16 is sharp or
  that interior insertions cost a positive fraction. Whether interior
  insertions are cheap is exactly the open point this note measures (§4)
  and isolates as a lemma (§5).
- **Forced insertions (saturation side):** a repair attaining the
  two-strip endpoint profile must insert at least
  (√2−1−o(1))·N^{1/4} new points in the strips (SINGER-STRIP), i.e.
  ι ≥ (√2−1−o(1))√m, and (PR #33) delete at least (1/16−o(1))m core
  points. PR #34's normalized edit constraints (κ ≥ (1/2)√(1−a²),
  ι ≥ √2−a, with a the asymptotic native core population near the cut)
  are the same requirement in normalized form; at a = 0.50 they give
  κ ≥ 0.4330, ι ≥ 0.9142. The Frobenius deficit closes the a → 1 escape
  hatch at widths o(q^{5/4}) in fixed characteristic
  (FROBENIUS-CLUSTER-DEFICIT.md); it is not revisited here.
- **Window scale:** m ≪ H ≪ m^{3/2}, the §5 regime of CYCLIC-DEFECTS.md
  (the same H as the local bound, burner (f) — see §6). The computation
  uses H = ⌊m^{1.25}⌋ and H = ⌊m^{1.45}⌋ (both in the regime). The
  defect Δ_H(B) is defined at this H; the missing classes of the PR #40
  §5 escape live at d ≳ m^{3/2} > H and contribute nothing to Defect_H
  (see §6).

## 2. The unconditional variance bound — and the mismatch

**Theorem 1 (variance/edit bound, unconditional).** Let B be a
cardinality-preserving Singer repair with k deletions (hence k
insertions) at the matched modulus, and let m ≪ H ≪ m^{3/2}. Then

    Δ_H(B) ≤ 2k/√m + 2k²/m.

In particular, if k = o(√m) = o(N^{1/4}) then Δ_H(B) = o(1), with the
explicit rate O(k/√m + k²/m). (Only the upper bound is claimed; the
lower bound is Δ_H(B) ≥ −1/2 + o(1) from Defect_H ≥ −(m−1)H(1−H/v)/2.
For the reduction only the upper bound matters, since burner (a)'s
premise forces liminf Δ_H ≥ c* > 0.)

*Proof.* Write X_c(B) = X_c(D) + I_c − D_c, where I_c, D_c are the window
counts of the inserted set I and deleted set K (|I| = |K| = k), and
μ = mH/v. Then

    Var(B) = Var(D) + 2Σ_c (X_c(D) − μ)(I_c − D_c) + Σ_c (I_c − D_c)²,

with Var(D) = (m−1)H(1−H/v) exactly (perfect core, Defect_H(D) = 0).
By Cauchy–Schwarz,
|Σ_c (X_c(D) − μ)(I_c − D_c)| ≤ √Var(D) · √Σ_c (I_c − D_c)².
Now Σ_c I_c² = Σ_{y,y'∈I} N(y,y') ≤ k²H, where N(y,y') ≤ H is the number
of length-H windows containing both y and y'; likewise Σ_c D_c² ≤ k²H;
hence Σ_c (I_c − D_c)² ≤ 2Σ_c I_c² + 2Σ_c D_c² ≤ 4k²H. So the cross term
is ≤ 2√(mH)·2k√H = 4kH√m, and

    2·Defect_H(B) = Var(B) − Var(D) ≤ 4kH√m + 4k²H,

i.e. Defect_H(B) ≤ 2kH√m + 2k²H, and dividing by mH gives the claim. ∎

**The mismatch (a result, not a failure to hide).** The saturation
regime — where burner (a)'s premise would force liminf Δ_H ≥ c* > 0 —
has k ≥ (1/16−o(1))m (PR #33) and ι ≥ (√2−1−o(1))√m (SINGER-STRIP).
There Theorem 1 gives Δ_H ≤ O(√m): vacuous. The unconditional
stability regime (k = o(√m)) and the saturation regime (k ≥ m/16) are
DISJOINT. The variance bound alone does not feed the reduction; it
cannot force the defect to vanish where (a) operates. What is needed is
a bound that is non-vacuous at k ~ m/16 — and that is exactly what the
insertion-cost analysis of §§3–5 supplies (conditionally).

*Remark.* Theorem 1 is sharp in form: clustered insertions of size ι
drive Defect_H up by ~ι²H/2 (pair-counting heuristic; Lemma 2 below
proves the rigorous lower bound (ι²−m)H/2), so no bound of the shape
Δ_H ≤ o(1) can hold for all repairs with k ≫ √m on variance grounds
alone; the obstruction, if any, must come from the Sidon cost of
building the cluster, not from counting windows.

## 3. Clusters drive the defect; clusters cost deletions

**Lemma 2 (cluster → defect; generalized CYCLIC-DEFECTS.md §5).**
Let B be Sidon, |B| = m, at the matched modulus, and suppose some cyclic
interval J of length ℓ ≪ H contains at least α√m points of B, with
m ≪ H ≪ m^{3/2}. Then

    Δ_H(B) ≥ (α² − 1)/2 − o(1).

*Proof.* The H−ℓ+1 windows containing J each satisfy X_c ≥ α√m while
μ = mH/v = o(√m); their contribution to the variance is at least
(H−ℓ+1)(α√m − μ)² ≥ (α²−o(1))mH. All other windows contribute ≥ 0, so
Var(B) ≥ (α²−o(1))mH. Subtracting the baseline (m−1)H(1−H/v) =
(1+o(1))mH and halving (variance identity, §1.1) gives
Defect_H(B) ≥ ((α²−1)/2 − o(1))mH. ∎

For α = √2 this is CYCLIC-DEFECTS.md §5 (Δ_H ≥ 1/2 − o(1)). The lemma
is position-blind: the cluster may sit anywhere, endpoint or middle.
Hence a middle cluster of size α√m with α > 1 would drive Δ_H ≥ c > 0
inside the edit budget — IF it can be built cheaply. That is the
counterexample this note hunts in §4.

**Lemma 3 (cluster cost ≥ worst single-insertion cost; rigorous).**
Let C ∩ D = ∅ and K ⊆ D with (D ∖ K) ∪ C Sidon. Let minK₁(c) be the
exact minimum deletion cost of inserting the single mark c against the
full core D (i.e. min |K_c| with (D ∖ K_c) ∪ {c} Sidon). Then

    |K| ≥ max_{c ∈ C} minK₁(c).

*Proof.* Fix c ∈ C. The pairs {c, y'} (y' ∈ D) and the core pairs {a, b}
collide exactly on the PR #33 zero-winding triples {y', a, b} (j = 0)
and on the symmetric pairs {y', y''} with y' + y'' = 2c (the two new
pairs {c, y'}, {c, y''} share the difference |c − y'|). These conflict
sets involve only core points, and they are present in the cluster
repair exactly as in the single insertion: the pairs {c, y'} exist iff
y' ∉ K, the pairs {a, b} exist iff a, b ∉ K, and no other inserted
point can remove them. So K must hit every one of c's conflict sets;
minK₁(c) is the minimum size of such a hitting set. Hence
|K| ≥ minK₁(c) for every c ∈ C. ∎

*Remark on the symmetric pairs.* The winding triples alone do not
suffice: e.g. D = {0,1,3}, v = 7, x = 2 has bad triples {0,1} and
{0,1,3}, whose minimum hitting set {0} leaves {1,2,3} non-Sidon
(difference 1 twice: {1,2} and {2,3}), because 1 + 3 = 2·2. The replay
caught this; the hitting-set instance must include the symmetric pairs
{y', y''}, y' + y'' = 2x. All minK₁ values in §4 are computed against
the corrected instance (triples + symmetric pairs) and verified by
direct Sidon testing of the repaired set.

## 4. Computation

Replay: `defect-stability-replay.mjs` (Node stdlib only, exact integer
arithmetic). Singer cores by the GF(q³) trace construction, verified
perfect, same method as `cyclic-defect-replay.mjs`. Exact minK₁(x) by
iterative-deepening hitting-set DFS (packing lower bound + memo), verified
by direct Sidon testing of every repaired set. Exact min cluster cost by
the static conflict-resolver hitting set (Lemma 3 lower bound as the
deepening floor); every cluster repair verified Sidon by direct testing.

### 4.1 Single-insertion cost profile — the middle is NOT cheaper

Exact minK₁(x) for 1,643 marks x (full sweeps at q = 7, 8, 13, 31;
stratified 400-sample at q = 61), each repaired set verified Sidon by
direct testing. PR #33's inequality (1) holds in all 1,643 cases
(rhs > 0 in 573). Mean deletion cost per t-bin (t = min(x, v−1−x)/v,
distance to the nearest endpoint):

| q | m | m/16 | meanK/m by t-bin [0,.1) [.1,.2) [.2,.3) [.3,.4) [.4,.5) | minK (all x) | minK/m |
|---|---|---|---|---|---|
| 7 | 8 | 0.50 | .239 .234 .250 .203 .216 | 1 | 0.125 |
| 8 | 9 | 0.56 | .214 .250 .259 .281 .283 | 1 | 0.111 |
| 13 | 14 | 0.88 | .228 .193 .190 .237 .208 | 1 | 0.071 |
| 31 | 32 | 2.00 | .196 .210 .225 .231 .233 | 3 | 0.094 |
| 61 | 62 | 3.88 | .199 .210 .222 .233 .236 | 9 (sampled) | 0.145 |

Three facts, all against the naive reading of PR #33:

1. **Flat in position.** meanK/m is ~0.19–0.28 in EVERY t-bin at every
   q. There is no endpoint/middle split: the middle (t ≥ 0.4) costs
   0.21–0.28m, the endpoints (t < 0.1) 0.19–0.24m. PR #33's bound shape
   (1/16 at endpoints, 0 in the middle) is an artifact of the
   Σb(y) ≥ M estimate, not the true cost.
2. **Flat in q, ~3.5× the constant.** The overall mean is ≈ 0.21–0.26m
   at every q (0.23, 0.26, 0.21, 0.22, 0.22), with no downward trend
   toward 1/16 = 0.0625. The zero-winding count itself is macroscopic
   everywhere: mean C₀/m = 0.46–0.83, RISING toward the middle (q = 31:
   0.53 at the endpoints → 0.73 in the middle; q = 61: 0.54 → 0.79).
   The middle is, if anything, more conflicted than the endpoints.
3. **Minima stay above 1/16.** min over all x of minK₁/m is 0.125,
   0.111, 0.071, 0.094, 0.145 at q = 7, 8, 13, 31, 61 — above 1/16 at
   every q (the q = 13 value 0.071 is the closest; the large-q minima
   0.094 and 0.145 are comfortably above). No cheap insertion exists at
   any tested position or scale.

**Cut-uniformity.** The same profile holds on affine images (different
cuts): q = 13, image (u = 62, c = 112), all 169 marks: meanK/m =
0.20–0.26, min 1. q = 31, image (u = 778, c = 946), 120-sample:
meanK/m = 0.20–0.22, min 4 (trace-core min 3). The cost profile is a
property of the core, not of the representative cut.

### 4.2 Cluster insertion — no cheap middle cluster at any tested q

Clusters C ⊂ J (thin interval, J ∖ D, C internally Sidon), exact min
deletions by the static conflict-resolver hitting set (§3, Lemma 3 lower
bound LB(C) = max_{c∈C} minK₁(c) as the deepening floor). 120 random
trials per configuration; maxDepth 12; 0 node-budget aborts anywhere.

| q | position | ι (α = ι/√m) | ℓ | trials feasible ≤ 12 | min LB | mean LB | budget m/16 |
|---|---|---|---|---|---|---|---|
| 31 | MIDDLE | 7 (1.24) | 74 | 0 / 120 | 8 | 8.64 | 2.00 |
| 31 | MIDDLE-small | 6 (1.06) | 54 | 0 / 120 | 8 | 8.72 | 2.00 |
| 31 | ENDPOINT-control | 7 (1.24) | 74 | 0 / 120 | 6 | 6.97 | 2.00 |
| 61 | MIDDLE | 10 (1.27) | 150 | 0 / 120 (all LB-blocked) | 15 | 16.42 | 3.88 |
| 61 | MIDDLE-small | 8 (1.02) | 96 | 0 / 120 (all LB-blocked) | 15 | 16.31 | 3.88 |
| 61 | ENDPOINT-control | 10 (1.27) | 150 | 0 / 120 (all LB-blocked) | 13 | 13.98 | 3.88 |

Consequences:

- **No counterexample at q ≤ 61.** At q = 31 the exact solver
  completed on all 360 trials and found NO cluster insertable within 12
  deletions — i.e. minK(C) ≥ 13 (> 0.40m) for every sampled cluster,
  middle or endpoint, against a budget of 2. At q = 61 the certified
  lower bound alone gives minK(C) ≥ 13–15 (> 0.20m) for every sampled
  cluster, against a budget of 3.88. The cheap-middle-cluster
  counterexample does not exist at any tested scale.
- **Joint cost exceeds the per-point bound.** At q = 31 the exact minK
  (> 12) far exceeds the Lemma 3 lower bound (min LB 8): cross-conflicts
  between inserted points add cost beyond the worst single point. The
  per-point bound is not tight, and the gap runs against the repair.
- **Endpoint is cheaper than middle, if anything.** The endpoint control
  has the LOWEST lower bounds (min LB 6 vs 8 at q = 31; 13 vs 15 at
  q = 61) — the reverse of the asymmetry PR #33's bound shape suggests.
  The deletion barrier is uniform, not endpoint-specific, in the data.

Caveat (finite-q, as throughout): α, ℓ, H separate only partially at
q = 31, 61 (ℓ/H ≈ 0.5 at q = 31 with H = ⌊m^{1.45}⌋; the §5 regime
m ≪ H ≪ m^{3/2} is asymptotic). The deletion-cost conclusions do not
depend on the H regime — minK(C) is H-independent — but the Δ_H values
a cheap cluster would carry are asymptotic (Lemma 2). Since no cheap
cluster exists at these q, no such Δ_H is exhibited. Larger-q searches
(q = 127, 251) are the natural continuation (§7).

### 4.3 Translation sanity

B_t = D + t has Defect_H(B_t) = 0 exactly (r ≡ 1: a translate of a
perfect set is perfect) with k = m−1 deletions — outside the subcritical
budget (m−1 ≫ m/16). Translations do not threaten stability; they show
that macroscopic deletions need not create defect, so the threat was
only ever small-deletion repairs with clusters. Verified at q = 7, 13, 31
for t = 1, 2, ⌊v/3⌋.

### 4.4 Escape-consistency spot check (PR #40 §5)

On the q = 7 best |A| = m concentrated set {0,2,7,25,39,52,55,56}
(cyclic-defect-results.md): global Z = P = 9 (matched modulus, as
required), while at small h the split is exactly the escape's:
h = 3: P_B(h) = 3, Z_B(h) = 0; h = 5: P_B(h) = 5, Z_B(h) = 0; h = 8:
P_B(h) = 6, Z_B(h) = 1; h = 15: P_B(h) = 6, Z_B(h) = 4. The finite
identities Z_B(h) ≤ holes_B(h) and C_B(h) − holes_B(h) ≤ P_B(h) ≤ C_B(h)
hold at every tested h. The duplicated classes sit at microscopic
scales, the missing classes accumulate at larger scales — the split
of §6, visible at finite q.

## 5. Conditional stability theorem and the open lemma

**Uniform Insertion-Cost Lemma (UIL — OPEN).** There is c₀ > 1/16 such
that for every Singer perfect difference set D and every x ∉ D,
minK₁(x) ≥ (c₀ − o(1))·|D| as |D| → ∞, uniformly in x and in the cut.

PR #33 proves the endpoint case (c₀ = 1/16 at t → 0, 1) and is vacuous
in the middle. UIL is the uniform strengthening. The computation (§4)
supports it — insertion-cost means ≈ 0.22m flat in position and in q,
minima 0.071–0.145m across q = 7–61, all above 1/16 — but a proof would
need a uniform lower bound on the zero-winding count C₀(x) (equivalently,
on the additive-triple count #{(a,b,c) ∈ D³ : a + c = b + x}) or a
stronger charging argument than PR #33's Σb(y) ≥ M estimate; no such
proof is given here.

**Theorem 2 (conditional stability).** Assume UIL. Let B be any Singer
repair (any |B| ≤ m; cardinality-preserving or not) with k deletions,
k ≤ (1/16 − o(1))m. Then, for all sufficiently large q, B has no
insertions at all, and Δ_H(B) ≤ 0; in the cardinality-preserving case
B = D and Δ_H(B) = 0 exactly.

*Proof.* If B has an inserted point c, Lemma 3 gives
k ≥ minK₁(c) ≥ (c₀ − o(1))m > (1/16 − o(1))m ≥ k (using c₀ > 1/16), a
contradiction. So I = ∅, B = D ∖ K, and then Δ(B) ⊆ Δ(D) gives
r_B(d) ≤ 1 for all d, so Defect_H(B) ≤ 0. In the cardinality-preserving
case |I| = |K| = k, so I = ∅ forces k = 0 and B = D, with
Defect_H(D) = 0 exactly. ∎

*Scope note.* Theorem 2 is stated for repairs of a Singer core at the
matched modulus. It does not cover non-Singer constructions, different
ambient intervals, or macroscopic replacement (k ≫ m/16) — those lanes
remain open, as in PR #33 §4. It also does not by itself give a #30
coefficient: it is a stability statement about the defect functional,
feeding (with burner (a)'s premise, under the re-scope, via the
realizability obstruction) the exclusion of the subcritical Singer
repair lane only.

## 6. Interface with the PR #40 §5 escape and the local bound

Three regimes, one window scale, no contradiction. All three use
m ≪ H ≪ m^{3/2} (the same H; the computation uses H = ⌊m^{1.25}⌋ and
⌊m^{1.45}⌋):

- **Concentrated regime (local bound, burner (f)).** Hypothesis: B has
  the endpoint profile — a joined cluster of (√2+o(1))√q marks in a thin
  interval (the two strips glued across the cut). Conclusion (Sven, Dec
  10; §5 generalized to |B| = q + O(√q)): cyclic variance ≥ (2−o(1))qH
  against a (1+o(1))qH baseline, forcing at least (1/2−o(1))q DOUBLED
  cyclic distances below H, i.e. Δ_H(B) ≥ 1/2 − o(1). The
  unmatched-modulus correction for |B| = q + O(√q) is
  H²[1 − (m'²−m'+1)/v] = O(H²/√m) = o(mH) (since H ≪ m^{3/2}), so it
  does not affect the Δ_H ≥ 1/2 conclusion. This is Lemma 2 with
  α = √2, extended off matched cardinality.
- **Escape (PR #40 §5).** Hypothesis: a benchmark-saturating sequence
  exists; B is its matched-cardinality trim (delete k−m middle points,
  keep both endpoint clusters). Conclusion: holes_B(h) = o(m) for every
  h = o(m^{3/2}), while P_B(h) = (1/2+o(1))m and Z_B(h) = o(m) at
  microscopic scales — yet globally Z_B = P_B ≥ (1/2−o(1))m, so at
  least (1/2−o(1))m missing cyclic classes lie OUTSIDE every microscopic
  scale, at d ≳ m^{3/2}. The defect splits: doubled classes BELOW H
  (short), missing classes OUTSIDE every microscopic scale (long).
- **Edit regime (this note).** Hypothesis: B is a subcritical Singer
  repair (k ≤ (1/16−o(1))m). Conclusion (Theorem 2, conditional on UIL):
  Δ_H(B) = 0. Unconditionally (Theorem 1): Δ_H(B) ≤ 2k/√m + 2k²/m,
  which is o(1) only for k = o(√m).

**Consistency.** The o(1) claim survives the forced short duplicates
because the hypotheses are disjoint: the local bound's duplicates are
forced by the endpoint profile, and the profile is excluded from the
subcritical edit regime by the deletion barrier — at the endpoints by
PR #33's theorem (inserting an endpoint mark costs ≥ m/16 deletions),
and uniformly by UIL (every insertion costs ≥ c₀m > m/16; empirically
c₀ ≈ 0.2, §4). A subcritical repair cannot have the profile, so it
cannot carry the forced short duplicates, so Δ_H = o(1) is compatible
with P_B(H) ≥ (1/2−o(1))q in the concentrated regime. Conversely, the
escape's B is not a subcritical Singer repair (it is a trim of a
hypothetical saturating set, with no core attached), so its
Δ_H ≥ 1/2 does not contradict Theorem 2.

**No hidden assumption about missing classes.** The stability bound
does not assume the missing classes live at microscopic scales — it
does not assume anything about them. Defect_H(B) only sums d < H; the
escape's missing classes live at d ≳ m^{3/2} > H and contribute exactly
nothing to Defect_H. The escape's Δ_H ≥ c comes from SHORT DUPLICATIONS
(P_B(H)), which is the local bound's content, not from missing classes.
The two statements compose rather than compete: stability says a
subcritical repair has no short duplications (Δ_H = o(1)); the escape
says a saturating trim has many short duplications and its missing
classes elsewhere. If the budget or window regime had to be revised to
accommodate the escape, it would be stated here — no revision is needed:
the budget (k ≤ (1/16−o(1))m) and the window (m ≪ H ≪ m^{3/2}) are
unchanged, and the escape is consistent with both.

## 7. What would falsify or complete this

- **Falsify stability:** a single insertion with minK₁(x) ≤ (1/16−o(1))m
  at some larger q (i.e. UIL false), or a cluster with forced deletions
  ≤ (1/16−o(1))m and Δ_H ≥ c > 0. Either would bottle the counterexample
  and kill the reduction as stated. The computation found neither at
  q ≤ 61; larger-q searches (q = 127, 251) are the natural continuation.
- **Complete stability:** prove UIL. The needed input is a uniform lower
  bound on C₀(x) (or on the additive-triple count) for all x, or a
  charging argument stronger than PR #33's Σb(y) ≥ M estimate. Fourier
  equidistribution gives interval discrepancy O(√q log v); whether it
  controls the winding signs uniformly is the precise open point.
- **Lean certification:** the finite core (winding identities,
  hitting-set exactness, variance identity at matched modulus) is to be
  Lean-certified (exit 0, zero sorry, standard axioms only); the
  asymptotic wrapper may stay written-first with the finite core
  certified, with the split stated exactly. Not started here.

## 8. Replay

`defect-stability-replay.mjs` (Node stdlib only, exact integer arithmetic;
run log `defect-stability-run.log`). Singer cores by the GF(q³) trace
construction, verified perfect, same method as `cyclic-defect-replay.mjs`.
Exact minK₁(x) by iterative-deepening hitting-set DFS (packing lower
bound + memo) over PR #33 winding triples PLUS symmetric pairs (§3
remark); every repaired set verified Sidon by direct testing. Exact min
cluster cost by the static conflict-resolver hitting set (Lemma 3 lower
bound as the deepening floor). Counts, all passing:

- (1) Single-insertion profile: 1,643 marks checked (q = 7, 8, 13, 31
  full sweeps; q = 61 stratified 400-sample); PR #33 inequality (1) holds
  in 1,643/1,643 (rhs > 0 in 573); all 1,643 repaired sets verified Sidon.
- (2) Cluster insertion: 720 random trials (6 configurations × 120);
  q = 31: 360 exact solver runs, 0 feasible within depth 12, 0 aborts;
  q = 61: 360 trials all LB-blocked (LB > 12), 0 aborts.
- (3) Translations: 9 cases (q = 7, 13, 31; t = 1, 2, ⌊v/3⌋),
  Defect_H = 0 exactly in all 9.
- (4) Escape spot check: 5 window scales on the q = 7 concentrated set,
  both finite identities hold at every scale.
- (5) Cut-uniformity: 289 marks on two affine images (q = 13 full
  sweep, q = 31 120-sample); all repaired sets verified Sidon.

Reproduction: `node defect-stability-replay.mjs` from
`research/sidon-three-defect/` (~10 s). No Lean builds run; no commits
made by the replay; nothing outside `research/sidon-three-defect/`
touched.
