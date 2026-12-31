# Transport / flux unification of the Sidon defect

Status: **DRAFT — written proof + exact replay only.** No Lean certification
claimed, no improved Erdős #30 bound asserted, no novelty claim. Follows
the PR #33 / PR #38 pattern. Base: `main` @ `16295eb`. Branch
`research/transport-flux`. This note unifies five existing representations
of the same signed defect structure; every input it uses is cited with its
source commit and status, and every bound it states as open is labelled
conjectural. The transport identity itself (the 1D formula
W_1(η⁺, η⁻) = Σ_t |J(t)|) is elementary and is replayed exactly in
`transport-flux-replay.py`; the two bounds of §4 are not proved here.

## 0. What this is

On the ordered separation lattice, the signed defect η, its cumulative
flux J, and the earth-mover distance W_1 are one object seen three ways.
The earlier cumulative separation deficit is −J (§2.4). Variance, prefix
kernels, collisions/holes, the cumulative deficit, and the proposed
homological filling are different representations of that one object
(§2). The point of the unification is not a new functional: it is that
the amplification program (full cumulative endpoint curve, finite-scale
cluster budget across multiple cells, bulk-cross difference costs,
minimizing the joint smoothing residual) and the Singer repair program
(weighted charging + subcritical-edit budget) are now both stated as
bounds on the SAME filling cost (§4), so the attack of §5 is a comparison
of two numbers with the same units, and the bottle (§5.3) names exactly
which lemma would make the comparison close.

Pinned HZ data used throughout (m = 128 / L = 6 / R = 8 certificate,
`cert_m128_L6_R8.json`, Svyable/erdos-30 @ 7a6e76d5):

    a = 1.3225455746939083,  b = 0.6721449458657326,
    γ = √(ab) = 0.942837379248193,  γ − 2√2/3 = 2.83377e-05,
    ρ = √(2b/a) = 1.0081871160876235,  h0 = √(a/b) = 1.4027292551219064.

## 1. Definitions (pinned)

Work in the **cyclic** setting, where the collision/hole duality lives.
Fix v odd and a linear Sidon set B ⊂ [0, v−1] with m = |B|. For
1 ≤ d ≤ T := (v−1)/2 let

    r_B(d) = 1_{d ∈ B−B} + 1_{v−d ∈ B−B} ∈ {0, 1, 2},
    η(d)   = r_B(d) − 1 ∈ {−1, 0, +1}.

Here B−B is the set of **positive integer differences** (load-bearing:
with modular differences the counting identity fails; CYCLIC-DEFECTS.md
§1). A class is Missing (η = −1, a hole), Perfect (η = 0), or Doubled
(η = +1, a collision). Write η⁺, η⁻ for the positive/negative parts:
η⁺(d) = 1 if d is doubled, η⁻(d) = 1 if d is missing, else 0. Their
total masses are P_B (doubled count) and Z_B (missing count).

**Flux.** J(0) = 0 and J(t) = Σ_{j=1}^{t} η(j) for 1 ≤ t ≤ T. Then
η(t) = J(t) − J(t−1): the defect is a discrete boundary, J is the
1-chain it bounds (§2.5).

**Counting identity.** Σ_{d=1}^{T} r_B(d) = |B−B| = C(m,2) (each positive
difference contributes exactly once: d ≤ T via the first term,
d > T via the second with v−d ≤ T). Hence

    J(T) = Σ η = C(m,2) − (v−1)/2.                              (1)

At **matched cardinality** (|B| = m, v = m(m−1)+1) this is 0, so
Z_B = P_B: hole mass equals collision mass. At **unmatched** modulus
(|B| = q+1+δ, v = q²+q+1) it is J(T) = qδ + δ/2 + δ²/2: for the
saturating untrimmed set (δ ≈ γ₀√q, γ₀ = 2√2/3) the terminal flux is
≈ γ₀q^{3/2} > 0 — the flux does *not* return to zero, and there are
that many more doubled than missing classes. The balanced W_1 below
applies at matched cardinality (e.g. the trimmed replacement, δ = 0);
the unmatched case uses the partial-transport reading of §1.1.

**Filling cost.** F(B) := Σ_{t=1}^{T} |J(t)|. This is defined for every
B, balanced or not.

**Theorem (1D transport identity, elementary).** If Σ η = 0 (matched
cardinality), then

    W_1(η⁺, η⁻) = Σ_{t=1}^{T} |J(t)| = F(B),                    (2)

where W_1 is the earth-mover distance on the line with ground metric
|·| (unnormalized counting measures). Proof: J(t) is the difference of
the two cumulative distribution functions, J(t) = F⁺(t) − F⁻(t), and
the 1D formula W_1 = Σ_t |F⁺(t) − F⁻(t)| holds because any transport
plan must move at least |F⁺(t) − F⁻(t)| units of mass across the cut
between t and t+1, and the monotone matching (k-th smallest collision
position to k-th smallest hole position) attains the bound. The
identity is replayed exactly in §6 (two independent computations).
Since J(T) = 0, the t = T term contributes nothing.

### 1.1 Unmatched modulus: partial transport

If J(T) = e ≠ 0, the two masses differ by |e| and no balanced transport
exists. The flux cost F(B) = Σ_t |J(t)| is then the minimal cost of
transporting the *common* mass min(P_B, Z_B) with the surplus |e| units
left in place (1D partial transport / flat norm with free disposal at
the boundary). The replay (§6) checks this boundary: for unbalanced
sets it verifies J(T) = C(m,2) − (v−1)/2 ≠ 0 and does *not* assert a
W_1 equality. Any flux lower bound quoted for the untrimmed saturating
set must be read in this partial-transport sense; the balanced form
applies to the trimmed replacement.

### 1.2 The flux is cyclic-native

The signed structure η ∈ {−1, 0, +1} needs the cyclic classes: a
linear Sidon set has only holes on the integer-difference side
(r^lin(d) = 1_{d ∈ Δ} ∈ {0, 1}, so η^lin(d) = −1_{d ∉ Δ} ≤ 0 — no
collisions). The HZ three-defect D = Σ_{d ∉ Δ(A)} C(d) is a
C-weighted count of *linear* holes. A missing cyclic class {d, v−d}
with d < H gives a linear hole at d, but the converse fails (a linear
hole at d need not be a cyclic hole: v−d may be present). The
cyclic-to-linear conversion is therefore itself a gap, bottled in
§5.3 as Lemma (C2L). The flux formalism below is cyclic; the HZ side
enters through the transfer of §2.1, and the conversion between the
two costs is open.

## 2. The five translations

### 2.1 Variance — the signed integral of the flux

The generalized window variance (CYCLIC-DEFECTS.md §3; matched modulus,
replay-verified) is

    Σ_c (X_c − mH/v)² = (m−1)H(1 − H/v) + 2·Defect_H(B),
    Defect_H(B) = Σ_{d=1}^{H−1} (H−d)·η(d),

with X_c = |B ∩ [c, c+H−1]| cyclically. (Unmatched modulus adds the
correction H²[1 − (m²−m+1)/v], verified exact in LOCAL-DEFECT-BOUND.md.)
Summation by parts (Abel) gives the flux form — the computation is
four lines, using η(d) = J(d) − J(d−1) and J(0) = 0:

    Defect_H(B) = Σ_{t=1}^{H−1} J(t).                           (3)

Hence the variance excess over the perfect-core baseline is the
**signed** integral of the flux over the window. Consequences:

- Σ_{t<H} |J(t)| ≥ Σ_{t<H} J(t) = Defect_H(B): the flux cost dominates
  the variance defect. Variance sees signed J; W_1 sees |J|. A flux
  profile that oscillates (collisions and holes interleaved at short
  scales) can have small Defect_H but large W_1 — variance is blind to
  cancellation, W_1 is not. This is the first disagreement point (§3).
- The local defect bound (LOCAL-DEFECT-BOUND.md, commit 10f708e,
  written + exact replay, not Lean-certified) reads in flux form as

      Σ_{t=1}^{H−1} |J(t)| ≥ Defect_H(B) ≥ (1/2 − o(1))·m·H      (4)

  for every window H in the regime m ≪ H ≪ m^{3/2} (ℓ = o(H), ℓ the
  joined endpoint-cluster length), under the cluster hypothesis. This
  is a *proven* (written+replayed) partial filling-cost lower bound:
  it sees only the flux below H. See §3 for its profile reading.

The HZ-side variance V = ‖u − (P/M)Q‖² is the mark-side analogue: the
squared L² distance of the kernel-smoothed occupancy from the endpoint
profile. Its flux form is the multi-cell reduction
(HZ-MULTICELL-RELAXATION-BARRIER.md, commit 3a409af): with the
phase-averaged endpoint cell-mass vector x (the deposit system of §2.2)
and K = Lm = 768,

    liminf N^{1/4}·V/2 ≥ Φ(x) := τ·Σ_r λ_r Σ_{i<K} ((p_r∗x)_i − w_{ri})²,

i.e. Φ is the squared L² distance between the kernel-smoothed flux x
and the certificate target w. The cover term is
lim N^{−1/4}B = Ψ(x) := 2τ·Σ_{i<K} x_i(F_i − 1). The transfer from
mark-side flux (x) to difference-side flux (J) loses information by
Jensen (averaging over phases and over the two ends); the loss is
load-bearing — see the QCQP witness in §5.1.

### 2.2 Prefix kernels — weighted averages of the flux

Two exact forms, both flux-native.

(a) **Layer-cake.** A prefix kernel is a mixture of prefix indicators:
for weights a_t ≥ 0, Σ_j (Σ_{t ≥ j} a_t)·f(j) = Σ_t a_t·(Σ_{j ≤ t} f(j)).
With f = η, the inner sum is exactly J(t). This is the Lean candidate
`prefix_mixture_identity` in the formal-conjectures fork
(`research/PrefixKernel.lean`, head a3f9f40, read firsthand): every
prefix-kernel functional of the defect is a weighted average of the
flux J(t). Its companion sign lemma (`positive_mixture_has_positive_prefix`)
says a nonnegative mixture of prefix kernels can have a positive total
only if some *pointwise* deficit is positive — i.e. prefix-kernel
functionals detect pointwise sign of η, never the cumulative/transport
structure. They cannot see W_1. Second disagreement point (§3).

(b) **Prefix counts and deposits.** The mark-side flux is the prefix
count F_N(j) = |A ∩ [0, j]|. On the first cell the HZ transfer is exact:
u_r(j) = p_{r,0}·F_N(j)/t, Q_r(j) = w_{r,0} (HZ-FIRST-CELL-INVERSE.md).
The multi-cell deposit system (barrier note §1) is the cell-averaged
increment of F_N: a mark at left distance kt+d deposits weight 1−d/t
in cell k and d/t in cell k+1; the resulting vector x is the
(discretized) derivative of the cumulative mark flux, normalized by
τN^{1/4}. So: F_N is the mark flux, x is its cell derivative, J is the
difference-side flux, and Φ(x) prices the smoothed mark flux against
w while F(B) prices the difference flux against itself. The two fluxes
are coupled only through the (open) phase-resolved transfer (§5.3).

### 2.3 Collisions / holes — the two masses being transported

Direct: η⁺ is the collision mass (doubled classes, P_B units), η⁻ is
the hole mass (missing classes, Z_B units). W_1(η⁺, η⁻) is the minimum
total distance over which collision mass must be moved along the
separation axis to fill the holes. The pairing/injection
(DEFECT-TRANSPORT.md + DefectTransport.lean, commit eb65857, Lean-checked
with 4.35.0-rc2, axioms propext/Classical.choice/Quot.sound only;
replayed over all 10,262 nonempty linear Sidon sets on odd circles up
to v = 19: 9,744 doubled classes, 6,468 three-mark, 1,638 four-sets)
is the flux form of the collision distribution:

    P = T + 2Q,

where T counts three-mark doubled classes (the two pairs share a mark)
and Q counts sorted four-sets {l < a < b < r} with
(r−l) + (b−a) = v. Swapping the two pairings is a fixed-point-free
involution on four-mark doubled classes. In flux terms: a short doubled
class (inner pair b−a < h) with a four-mark nested realization and the
inner pair isolated (a−l ≥ h, r−b ≥ h) injects into a *distinct* bulk
doubled class at scale ≥ h (`short_to_bulk`, `bulk_class_injective`).
So isolated short collision mass cannot all sit below h: it is matched
injectively to bulk collision mass. The three-mark classes T are the
unpaired remainder — flux the involution cannot move. The next gate is
quantitative and open: what fraction of the short doubled classes
forced by endpoint concentration have isolated inner pairs? Until that
fraction is bounded below, the injection does not price the flux.

### 2.4 Cumulative deficit — minus the flux

The earlier cumulative separation deficit is exactly

    D(t) := Σ_{j=1}^{t} (1 − r_B(j)) = −J(t).                    (5)

(The algebra is immediate: Σ(1−r) = t − Σr, J = Σr − t.) The local
defect bound + PR #40 §5 split ("doubled short, missing long") is the
flux profile: J(t) rises fast and stays near its plateau P_B through
the window scale H (nearly all doubled classes lie below H, almost no
missing classes do — the local bound's content, §2.1), and the payback
(the holes that return J to 0 at matched cardinality) happens at
t > H (PR #40 §5: missing classes escape outside every microscopic
scale). At unmatched modulus the profile instead ends at J(T) ≈ qδ
(§1): the excess doubled classes are paid for by the cardinality
excess, not by holes. The flux cost F(B) = Σ|J| is then at least the
plateau height times the plateau length — the lower bound (4) — and
the *unknown* is the payback distribution above H: W_1 prices exactly
where the holes sit. If the payback could sit just above H, the cost
is ~P_B·H; if it is forced to the far end (scale ~T), the cost is
~P_B·T. Pricing the payback is the amplification problem (§5).

### 2.5 Homological filling — the defect as a boundary

η is a 0-chain on {1, …, T} with total mass Ση. At matched cardinality
Ση = 0: η is a cycle, and η = ∂J exhibits J as its filling 1-chain
(J(t) on the edge t−1 → t). The filling mass is |J|₁ = Σ_t |J(t)|,
and (2) says the *minimal* filling mass is W_1(η⁺, η⁻): the minimal
filling of the defect, in the Federer–Fleming sense, is the
earth-mover distance. Non-minimal fillings cost more; the gap between
a proposed filling's cost and W_1 measures its inefficiency.

- The pairing involution (§2.3) is *not* a filling of η: it transports
  η⁺ mass to η⁺ mass. It constrains the shape of J (short collision
  mass forces bulk collision mass), i.e. it constrains admissible
  fillings, but does not fill η itself.
- The weighted charging candidate (§4.2) is a filling of a different
  kind: it fills the hole mass η⁻ by deletion mass, via a charge map
  from missing classes to deleted marks with fiber bound L. Its cost
  is |D_del|·L·H, an upper bound on what deletions can account for —
  a filling-cost *upper* bound, not a lower one.
- The deletion-star phenomenon (DELETION-STAR.md: one deletion can
  clear arbitrarily many conflicts, a star through one point, no pair
  shared) is a filling with *unbounded* fiber: without the incidence
  bound L, charging is vacuous. The incidence hypothesis is what makes
  the charging filling nontrivial — and it is unproved (§4.2).

## 3. Where the translations agree and where they don't

**Local defect bound (Umaru profile, 10f708e) and cyclic-hole
localization (PR #38 / PR #40).**

Agreement — all five representations say the same thing about the
forced flux:

- Variance: Defect_H ≥ (1/2−o(1))mH (signed integral of J large).
- Prefix kernels: the prefix fluxes J(t) are predominantly positive
  on [1, H) — every nonnegative prefix-kernel mixture of η with mass
  below H is positive.
- Collisions/holes: P_B(H) ≥ (1/2−o(1))q doubled classes below H.
- Cumulative deficit: D(t) = −J(t) is predominantly negative below H
  (deficit of holes, surplus of collisions).
- Filling: the flux cost below H alone is ≥ (1/2−o(1))mH (4).

Disagreement — what each representation *cannot* see:

1. **Signed vs absolute.** Variance (3) and prefix-kernel mixtures see
   ΣJ, not Σ|J|. An oscillatory flux (short-scale interleaving of
   collisions and holes) could keep Defect_H small while F(B) is large.
   The local bound rules out oscillation *on average* below H, but
   says nothing about oscillation above H, where the payback lives.
   Only the filling/W_1 form prices the payback.
2. **Balanced vs partial.** The W_1 identity (2) is balanced
   (matched cardinality). The local bound is proved at *unmatched*
   modulus (δ = O(√q)), where the flux cost is partial transport
   (§1.1) and J(T) ≈ qδ ≠ 0. The balanced reading applies to the
   trimmed replacement (δ = 0); the untrimmed saturating set's flux
   never pays back. Do not quote (2) for the untrimmed set.
3. **Cyclic vs linear.** The flux is cyclic-native (§1.2). The HZ
   defect D is linear. The local bound forces *cyclic* doubled classes
   below H (a short difference present *and* its long complement
   present); D counts *linear* missing short differences. The two
   counts are linked only through the open conversion Lemma (C2L).
   In particular the local bound does not by itself force D > 0 — a
   set can have all short differences present (D_{<H} = 0) and still
   carry the full cyclic flux, with the payback in long holes that D
   weights by small C(d).
4. **Mark-side vs difference-side.** V/Φ price the smoothed *mark*
   flux x against w; F(B) prices the *difference* flux against itself.
   The transfer between them is Jensen loss (phase averaging, two-end
   averaging). The QCQP witness (§5.1) shows the loss is load-bearing:
   the finite relaxation's optimum (Φ + Ψ ≈ 2.126e-5) sits below the
   gap. The flux unification does not remove that loss; it locates it
   (in the transfer, §2.2(b)) and names the repair (phase-resolved
   transfer, §5.3).

## 4. The two bounds, stated exactly

### 4.1 (a) Filling-cost LOWER bound forced by endpoint geometry

**Proven instance 1 — partial flux bound (local bound, written +
replayed).** Under the hypotheses of LOCAL-DEFECT-BOUND.md §1 (joined
endpoint cluster of size ≥ (√2−o(1))√q in a cyclic interval of length
ℓ = o(q^{3/2}); window m ≪ H ≪ m^{3/2} with ℓ = o(H); unmatched
modulus |B| = q+1+δ, |δ| ≤ C√q):

    F(B) ≥ Σ_{t=1}^{H−1} |J(t)| ≥ (1/2 − o(1))·m·H.             (LB-1)

Status: written derivation + exact replay (10f708e), not
Lean-certified. Partial: it sees only t < H.

**Proven instance 2 — first-cell HZ-side bound (written + exact
rational checks).** For the fixed m = 128 certificate, along any
sequence with c_N → γ (HZ-QUANTITATIVE-INVERSE-PENALTY.md, e100e95):

    liminf N^{1/4}·V ≥ t·A₀·(17/10000)² ≥ 1.7051e-12,
    limsup c_N ≤ γ − 8.5255e-13,                                (LB-0)

with t = 1/100000, A₀ = Σ_r λ_r f_r² > 59/1000, from the forced
first-cell mass c ≈ 0.7126066 vs the quadratic budget 1/√2 ≈
0.7071068 (2c² ≈ 1.015616 > 1). Flux reading: the first cell forces a
positive smoothed-flux residual Φ of at least that size. This is a
lower bound on the *HZ-side* filling cost Φ, not on the cyclic F(B);
the two are related only via the open transfer/conversion lemmas.
It is an independent variance loss, not a claim about cyclic defect
localization or the Umaru renewal profile.

**Conjectural target — full-curve flux bound (LB-full).** Let A_N be a
saturating sequence at the m = 128 certificate (c_N → γ) and let x be
its phase-resolved cumulative endpoint curve (the full K = 768-cell
deposit system, fractional offsets retained, both ends, bulk-cross
difference costs included). Then the target is the conjunction of:

  (i) **Full-curve flux lower bound:** the phase-resolved transfer
      forces F(A_N) ≥ f_full(m, H) with f_full strictly larger than
      the LB-1 bound (4) at every window in the regime — i.e. the
      later cells, the phase resolution, and the bulk coupling each
      add positive filling cost that LB-1 (first cell / averaged
      phases / endpoint-only windows) does not see;
  (ii) **Conversion lemma (open):** a flux lower bound F(A_N) ≥ f
      implies a three-defect lower bound
      N^{1/4}D + (N^{1/4}/2)V + N^{−1/4}B ≥ g(f) with g(f) > γ − c₀
      whenever f ≥ f_full — i.e. the cyclic filling cost converts
      into coefficient penalty.

Either half alone is insufficient: (i) without (ii) does not touch the
coefficient (cf. §1.2, §3 point 3); (ii) without (i) has nothing to
convert. The amplification items of §5.1 are the proposed routes to
(i); Lemma (C2L) + the bulk-compatibility lemma are the proposed
routes to (ii). No constant in (i) or (ii) is pinned here: pinning
f_full and g is itself part of the attack.

### 4.2 (b) Filling-cost UPPER bound permitted by subcritical Singer edits

**"Subcritical" pinned exactly** (DEFECT-STABILITY.md §1.2, commit
c1b65de, written + exact replay, not Lean-certified). Ambient: Singer
perfect difference set D ⊂ Z/v, v = q²+q+1, m = |D| = q+1. A Singer
repair is B = (D ∖ K) ∪ I, K ⊆ D deleted, I ∩ D = ∅ inserted, B Sidon,
|B| = m (cardinality-preserving, |K| = |I| = k). The edit budget is
the deletion count k. **Subcritical budget: k ≤ (1/16 − o(1))·m.**
The constant 1/16 is PR #33's threshold: inserting even ONE endpoint
mark forces k ≥ (1/16 − o(1))m. Position-dependent form:
k/m ≥ max(0, 1/16 − min(t, 1−t)/4) − o(1) for an insertion at
normalized position t; macroscopic at the endpoints, VACUOUS in the
middle (t ∈ [1/4, 3/4]). PR #33 makes no claim that 1/16 is sharp or
that interior insertions cost a positive fraction.

**Unconditional upper bound (Theorem 1, DEFECT-STABILITY.md).**
With Defect_H(B) = Σ_{d<H} (H−d)(r_B(d) − 1) and
Δ_H(B) = Defect_H(B)/(mH), for a repair with k edits,

    Δ_H(B) ≤ 2k/√m + 2k²/m.                                     (UB-1)

It gives stability (Δ_H = o(1)) only for k = o(√m) = o(N^{1/4}) — a
regime DISJOINT from saturation, where PR #33 forces
k ≥ (1/16−o(1))m and SINGER-STRIP forces
ι ≥ (√2−1−o(1))·N^{1/4} inserted points in the strips. The
unconditional bound does not feed the reduction. (Window scale:
m ≪ H ≪ m^{3/2}, the same H as the local bound.)

**Weighted charging (Lean candidate, explicit hypothesis).** In the
formal-conjectures fork, branch `research/cyclic-defect-edit-stability`
(`research/CyclicDefectEditStability.lean`, read firsthand at head
a3f9f40; the brief's commit 2d4ec8f2cfb470a1743ed6b80cd27712d7f39593
was not resolvable in this clone — the file content is as described),
theorems `weighted_charge_bound` and `deletion_budget` prove the
finite charging step:

    Σ_{a ∈ M} w(a) ≤ |D_del| · L · H,                           (UB-2)

for a missing-class set M, deleted-mark set D_del, charge map
M → D_del, weights w(a) ≤ H, fibers ≤ L. The **geometric incidence
bound** — each deleted mark accounts for at most L missing classes,
uniformly — is an EXPLICIT HYPOTHESIS of the file ("this file proves
the finite charging step, not the HZ inverse theorem"), not a proved
fact. Flux reading: the deletion filling accounts for at most
|D_del|·L·H of weighted hole mass. Formal-conjectures PR #22 is OPEN
("Research: one-sided cyclic defect stability under Singer edits").

**Conditional upper bound (Theorem 2, DEFECT-STABILITY.md).** Assuming
the Uniform Insertion-Cost Lemma (open, §5.3), every subcritical repair
has Δ_H(B) = 0 exactly. Computation supports the lemma at q ≤ 61 (720
trials): single-insertion cost mean ~0.22m, flat in position and q,
minima 0.071–0.145m, all above 1/16, NO middle discount — but that is
evidence, not a proof.

**UB-flux (combined statement).** For a subcritical repair
(k ≤ (1/16−o(1))m), the filling cost attributable to the repair is at
most k·L·H in weighted-hole units (UB-2), and its normalized defect is
at most 2k/√m + 2k²/m (UB-1). A subcritical repair therefore cannot
supply the filling the endpoint geometry requires IF the required
weighted hole mass exceeds (1/16)·m·L·H. The "if" is the comparison of
§5; the constants L (open incidence constant) and the saturation-scale
hole mass are not pinned.

## 5. Attack assessment: can the lower bound exceed the upper bound?

**Verdict: not with current estimates, and as stated the comparison is
not even well-posed — the two bounds live in disjoint regimes.**
The lower bound (LB-0/LB-1) lives at saturation; the upper bound
(UB-1/UB-2) lives subcritical, and saturation *forces* the repair out
of the subcritical regime (k ≥ (1/16−o(1))m). So (b) does not
constrain saturation at all as currently pinned, and (a) does not reach
(b)'s regime. Closing the attack needs a bridge lemma (the Uniform
Insertion-Cost Lemma, §5.3) that makes (b) apply at saturation, or an
amplification that raises (a) by the amounts below. No bound is claimed
here that has not been proved; the numbers below are the size of the
hole, not a result.

### 5.1 The two gaps, in transport language

**Gap 1 — first-cell penalty vs full gap: ~7.5 orders.** LB-0 gives a
coefficient penalty of 8.5255e-13 against a required 2.83377e-5:

    (γ − 2√2/3) / 8.5255e-13 ≈ 3.32e7.

The first-cell overrun itself is not tiny (2c² − 1 ≈ 1.5616e-2, a 1.6%
budget overrun), but the finite-scale stability extraction keeps only
~1/1.8e10 of it as coefficient penalty (0.015616 → 8.5255e-13). The
amplification must recover that extraction loss. In flux terms: the
first cell forces a flux residual that the stability argument prices
at 1.7e-12 in N^{1/4}V units; the full curve (768 cells), the phase
resolution, and the bulk coupling must price the *same* forced profile
at ~3.3e7 times that rate. Nothing in hand suggests any single item
is worth 7 orders; the hope is a change of scaling, not a constant
factor — see item (B) below.

**Gap 2 — relaxation shortfall: 7.07e-6 in Φ + Ψ.** The finite
multi-cell QCQP relaxation is KILLED as a standalone route by a
rational witness (HZ-MULTICELL-RELAXATION-BARRIER.md, 3a409af):
Φ ≈ 1.4635e-5, Ψ ≈ 0.6628e-5, sum ≈ 2.126e-5 < 2.834e-5. The witness
already pays ~75% of the gap; the amplification must add

    (γ − c₀) − (Φ + Ψ)_witness ≈ 2.83377e-5 − 2.12635e-5 ≈ 7.07e-6

of *additional* filling cost beyond the relaxation's optimum — a ~33%
increase over the witness's Φ + Ψ, not 7 orders. Gap 1 and Gap 2 are
different framings of the same hole: Gap 1 measures the first-cell
penalty against the full gap; Gap 2 measures the *unamplified
relaxation* against the full gap. The operative target for the
amplification program is Gap 2: add ≥ 7.1e-6 of filling cost that the
finite relaxation cannot see. Any proof using only the finite
relaxation's constraints cannot work — the witness is a rational
counterexample to the relaxation — so amplification (A)/(B)/(C) is
necessary, not optional.

**Amplification items, priced in flux terms (barrier note §3):**

- (A) **Phase-resolved transfer.** Retain the fractional-offset flux
  J_d(t) instead of the averaged flux. The Jensen loss is an extra
  nonnegative within-cell variance. Plausible size: bounded by the
  within-cell variance of the profile — a constant-factor correction
  to Φ, not an order-of-magnitude one. Necessary bookkeeping, unlikely
  to close Gap 2 alone.
- (B) **Shared missing-difference measure.** All windows share the
  SAME hole measure η⁻. This is the one item that can change the
  scaling: the flux formulation makes it concrete — the shared measure
  is η⁻, its cumulative −J(t) is pinned below H by the local bound
  (plateau ≈ P_B), and its total mass is P_B ≥ (1/2−o(1))m. The
  remaining unknown is the payback distribution above H, and W_1 is
  exactly the functional that prices it. BUT: as the barrier note
  warns, merely adding a free nonnegative hole measure still admits a
  zero measure in the endpoint relaxation — (B) needs a *forcing*
  constraint, i.e. the local bound's plateau plus a lower bound on the
  payback distance. The flux form supplies the plateau; the payback
  distance is still open (see §5.3).
- (C) **Bulk compatibility.** The endpoint constraints charge only the
  first/last K cells; the bulk residual variance must be charged to
  the same flux. Missing lemma: an exact convolution commutation /
  certified filter inequality relating bulk boxcar energy to the HZ
  projection residual. Without it, the relaxation can dump residual
  variance into the bulk for free — which is plausibly where the
  witness's slack lives.

**Upper-bound side.** The upper bound must come *down* in the sense
that matters: (b) as pinned caps what a *subcritical* repair can fill,
but saturation repairs are not subcritical. What would make (b) bite
at saturation is the Uniform Insertion-Cost Lemma (§5.3): if every
insertion costs ≥ (1/16−o(1))m deletions uniformly in position, then
the number of insertions a repair can afford is capped, hence the
total filling capacity is capped by ι·(cost per insertion) rather than
by the raw deletion count k (which macroscopic replacement can inflate
arbitrarily — the translation-killed bridge shows macroscopic
replacement need not destroy coverage). Until that lemma lands, (b)
cannot be compared against (a) at saturation at all.

### 5.2 What the flux view buys

It does not close either gap. What it does: (i) it makes item (B)
concrete — the shared measure is η⁻ with its cumulative pinned below
H, so the amplification reduces to pricing one unknown, the payback
distribution above H; (ii) it replaces five separate deficit
bookkeepings with one flux J (the Abel identity (3) and the layer-cake
identity make the conversions exact, not analogies); (iii) it isolates
the comparison as two numbers in the same units (filling cost), with
the regime mismatch (§5) stated exactly instead of hidden in
different notations.

### 5.3 Bottled obstructions (ranked by leverage)

1. **Uniform Insertion-Cost Lemma (open; highest leverage).** Every
   insertion — including middle insertions (t ∈ [1/4, 3/4], where
   PR #33 is vacuous) — costs ≥ (1/16−o(1))m deletions, uniformly in
   position. Would extend the upper bound (b) from subcritical-only to
   saturation-applicable (Theorem 2: Δ_H = 0 exactly for subcritical
   repairs; at saturation it would cap total filling capacity by the
   insertion count). Evidence: q ≤ 61, 720 trials, mean ~0.22m, no
   middle discount — but no proof. Without it, lower-vs-upper is
   ill-posed at saturation.
2. **Payback-distance lower bound (open).** The holes forced by the
   local bound's plateau must sit at distance ≥ h_pay from the
   collisions, with h_pay large enough that W_1 exceeds the
   relaxation's slack (Gap 2: ≥ 7.07e-6 in Φ + Ψ units). Candidate
   mechanisms: finite-scale cluster budget across multiple cells,
   bulk-cross difference costs, the middle's triple conflicts
   (VARIABLE-CUT-PIN: the middle must fill holes at several scales at
   once). None is proved. This is the amplification item (B) made
   precise.
3. **Conversion lemmas (open).** (C2L) cyclic-to-linear: convert a
   cyclic flux lower bound into a lower bound on the HZ linear defect
   D (one-sided inclusions pinned in §1.2; the inequality runs the
   wrong way for a direct conversion, so a new idea is needed).
   Bulk-compatibility: relate bulk boxcar energy to the HZ projection
   residual (amplification item (C)). Without these, a flux lower
   bound — even a large one — does not convert into coefficient
   penalty.
4. **Isolated-inner-pair fraction (open; the pairing gate).** What
   fraction of the short doubled classes forced by endpoint
   concentration have isolated inner pairs (four-mark, nested,
   a−l ≥ h, r−b ≥ h)? The injection (§2.3) prices only that fraction;
   the three-mark remainder T is invisible to it. A lower bound on
   the fraction would turn the injection into a flux lower bound
   above h.

If the attack stalls, it stalls at (1) first: without the Uniform
Insertion-Cost Lemma the upper bound does not apply where the lower
bound lives, and no amplification of the lower bound can produce a
contradiction against an upper bound that does not constrain the
regime.

## 6. Replay

`transport-flux-replay.py` (stdlib only, fixed seed) verifies the
transport identity (2) and the Abel identity (3) exactly — integer
arithmetic, two independent computations of W_1 (prefix flux vs
monotone matching). Run log: `transport-flux-run.log`.

    2,061 Sidon sets checked in total.
    1,049 balanced identities W_1 by flux == W_1 by matching.
    19,102 Abel checks Defect_H = Σ_{t<H} J(t) (every window, every set).
    1,012 unbalanced boundary cases: J(T) = C(m,2) − (v−1)/2 ≠ 0, no
      balanced transport asserted (partial-transport reading, §1.1).
    76 zero-flux cases (Singer perfect sets q = 2, 3, 4, asserted
      perfect mod v in-script, plus small-v degenerate sets): η ≡ 0,
      J ≡ 0, W_1 = 0.

Corpora: (1) exhaustive Sidon subsets, odd v = 3..13; (2) Singer sets
{0,1,3} (v = 7), {0,1,3,9} (v = 13), {0,1,4,14,16} (v = 21);
(3) all cardinality-preserving single swaps of those Singer sets that
stay Sidon (8 + 21 + 24); (4) random Sidon sets at matched moduli
v = 31 (m = 6) and v = 43 (m = 7), plus m ± 1 sizes for the boundary
case. All checks passed, exit 0.

The replay checks the *identity* (2) and the *Abel* identity (3). It
does not check any bound in §4 or §5: LB-0, LB-1, UB-1, UB-2 are cited
from their own replays (e100e95, 10f708e, c1b65de, a3f9f40), and
LB-full is conjectural.

## 7. Lean certification target (future — not attempted here)

No Lean build was attempted (machine contended; per task). The
transport identity as a Lean lemma is a future certification target.
Candidate exact statements (to be pinned against Mathlib API before
attempting):

    -- Abel identity: the window defect is the prefix sum of the flux.
    theorem defect_flux_abel (η : ℕ → ℤ) (H : ℕ) :
      ∑ d ∈ Finset.Icc 1 (H - 1), (H - d) * η d
        = ∑ t ∈ Finset.Icc 1 (H - 1), ∑ j ∈ Finset.Icc 1 t, η j

    -- 1D transport identity: with W_1 defined as the monotone-matching
    -- cost (or as the infimum over transport plans), for η : Fin T → ℤ
    -- with ∑ η = 0, W_1(η⁺, η⁻) = ∑ t, |∑ j ≤ t, η j|.

The Abel identity is the natural first target (pure summation by
parts; the replay's 19,102 checks are its evidence). The W_1 identity
needs a definition of W_1 for finitely supported integer measures —
either the monotone-matching cost (concrete, replay-matched) or the
transport-plan infimum (then the matching equality is the theorem).
Either way the finite combinatorial core is the certifiable part; the
asymptotic wrapper (LB-full) stays written-first. Standard axioms only
(propext, Classical.choice, Quot.sound), zero sorry — per the
publication gate, nothing here is submission-ready.

## 8. Sources and status

- Three-defect identity, HZ parameters: `research/sidon-three-defect/
  README.md` (PR #30 lane; 926 exact checks, `ledger.py`).
- First-cell obstruction + quantitative penalty: HZ-FIRST-CELL-INVERSE.md
  (PR #38) and HZ-QUANTITATIVE-INVERSE-PENALTY.md (e100e95): c ≈
  0.7126066, 2c² ≈ 1.015616, liminf N^{1/4}V ≥ 1.7051e-12,
  limsup c_N ≤ γ − 8.5255e-13. Written + exact rational checks.
- Direct HZ comparison CLOSED: RENEWAL-GAP-IDENTITY.md (PR #40, 4b03aaf):
  E + 2C = b − 2ρ/3. Do not pursue the scalar Q(0) comparison.
- Multi-cell QCQP relaxation KILLED: HZ-MULTICELL-RELAXATION-BARRIER.md
  (3a409af): Φ ≈ 1.4635e-5, Ψ ≈ 0.6628e-5, sum ≈ 2.126e-5 < 2.834e-5.
- Local defect bound: LOCAL-DEFECT-BOUND.md (10f708e): P_B(H) ≥
  (1/2−o(1))q, Defect_H ≥ (1/2−o(1))mH. Written + exact replay.
- Pairing/injection: DEFECT-TRANSPORT.md + DefectTransport.lean
  (eb65857, on `research/sidon-three-defect-stability`): P = T + 2Q.
  Lean-checked, 4.35.0-rc2, standard axioms only.
- Cyclic defects / variance identity: CYCLIC-DEFECTS.md (PR #38) and
  VARIABLE-CUT-PIN.md (cumulative deficit, PR #33/34 budgets, Frobenius
  gap, translation-killed bridge).
- Subcritical stability: DEFECT-STABILITY.md (c1b65de): Δ_H ≤ 2k/√m +
  2k²/m; conditional Theorem 2; Uniform Insertion-Cost Lemma open.
- Weighted charging: `research/CyclicDefectEditStability.lean`,
  formal-conjectures fork, branch `research/cyclic-defect-edit-stability`,
  head a3f9f40 (read firsthand): Σ w(a) ≤ |D_del|·L·H, incidence bound
  an explicit hypothesis. PR #22 OPEN.
- Prefix kernels: `research/PrefixKernel.lean`, same fork/head:
  `prefix_mixture_identity`, `positive_mixture_has_positive_prefix`.
- Realizability: RENEWAL-REALIZABILITY.md (PR #45 draft): endpoint
  lemmas, saturated standard-identity family, reflection route
  falsified (501/2342 violations).
- No improved Erdős #30 bound is asserted anywhere in this note. No
  Palomar submission. No flagged content processed (postprint PP-0008
  clone, 1218 worktree, erdos-1168 clone untouched).
