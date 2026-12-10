# Renewal-profile realizability: pin, exact endpoint lemmas, and the amplification interface

2026-12-10. Written derivation + exact replay; no Lean certification, no
improved Erdős #30 bound, no novelty claim. Two parts: (i) a firsthand
replay report for PR #40 (RENEWAL-GAP-IDENTITY.md), recording the direct
HZ endpoint-weight comparison as CLOSED; (ii) the intrinsic
renewal-profile realizability attack — the exact statement of simultaneous
realizability, three exact endpoint lemmas, three saturation lemmas showing
no inequality in the balance/variance/Fourier/energy family obstructs it,
one falsified reflection route, and the precise interface to the
amplification reductions (A)/(B)/(C) of
HZ-MULTICELL-RELAXATION-BARRIER.md. Burner (e) has the lead on the
amplification formulation; this note supports it and does not duplicate it.

Pinned parameters throughout (cert_m128_L6_R8.json, erdos-30 commit
7a6e76d582aa4eb12bc9265c8654b1faea418239): a = 1.3225455746939083,
b = 0.6721449458657326, √(ab) = γ = 0.942837379248193,
γ₀ = 2√2/3 = 0.9428090415820634, gap γ − γ₀ = 0.000028337666130,
σ = √(a/b) = 1.4027292551219064, ρ = √(2b/a) = 1.0081871160876235.

## 0. PR #40 replay report (firsthand)

PR #40 (Svyable/unsolved-math-lab, draft, branch
`research/renewal-gap-identity`, commit
`4b03aaf06818ad84dd3a3f69f624a9e380bf6ff5`, +203/−0, files
RENEWAL-GAP-IDENTITY.md, renewal-gap-replay.cjs, trim-replay.py, stacked on
PR #38's branch). Read firsthand via the git blob API at that commit.

### 0.1 The PR's own replays, run firsthand

`node renewal-gap-replay.cjs <cert_m128>`: exact BigInt fractions match §4
verbatim (a = 132254557469390834319930999218688 / 10³²,
b = 8603455307081380931149379697264388 / (128·10³²)); a, b, σ, ρ, γ and the
gap reproduce to all printed digits. Cutoff table: J(12) =
0.1639477288744474 vs J-target 0.1639477288744507 (diff −3.3e-15);
E(12) = 0.000015476517909629197 (note: ...9217); σE =
0.000021709364439255034; 2σC ≈ 0.0000066283016860653; penalty at cutoff 12
0.000028337666125242473 vs gap 0.000028337666129640837 (residual 4.4e-15 is
the tail beyond cutoff 12, consistent with J − J-target). Penalty values at
cutoffs 4/6/8 agree with the note to ≤1e-15 absolute (last-digit float
noise only). `python3 trim-replay.py`: `{'trim': 68265, 'seam': 51379}` —
exact match. Quadrature is a floating-point diagnostic, not exact
certification; the trim counts are exact finite checks.

### 0.2 Independent verification (own code, `pr40-replay-verify.py`)

- Exact (a, b) from the cert by independent `Fraction` assembly: equal to
  the note's unreduced BigInt fractions. (One false alarm during the check:
  my first assertion compared against mistyped denominators 10³⁵ and
  128·10³⁴ — my error, not the note's; the cert denominators are 10³² and
  128·10³².)
- Cancellation (2) at 60-digit `Decimal` precision:
  σ(b − 2ρ/3) − (√(ab) − 2√2/3) = 1.45e-60. The coordinator's 1.7e-16 was
  float noise; the identity is exact algebra given (1), and the Decimal
  check confirms it to 1e-55.
- Renewal correlation identity R(d) = d/2 for 0 < d < 1 (§2), by own
  10-point Gauss–Legendre quadrature (breakpoints at integers and
  integers − d, T = 14): |R(d) − d/2| ≤ 7.2e-10 at d = 0.1, 0.25, 0.5,
  0.75, 0.9. First mass ∫₀¹⁴(u − 1) = −0.166666666519 vs −1/6.
- Kernel identity (1) for the uniform kernel: ∫(g−1)² = 0.081985571203 vs
  target 0.081985571203 (diff +8.3e-17). For all 8 cert kernels (separate
  numpy quadrature — the step kernels need the full kink breakpoint set
  {kρ + i/m}, which my first pure-Python attempt missed, giving a spurious
  −0.016 error; the `.cjs` splits at exactly those points): per-kernel
  diffs ≤ 8e-16; λ-weighted J = 0.16394772887439135 vs J-target
  0.1639477288744507 (diff −5.9e-14, within the 12-digit print rounding of
  the per-kernel values).

### 0.3 Verdict: direct HZ endpoint-weight comparison CLOSED

The HZ boundary weight is eight distinct vectors w_r, not a scalar; the
endpoint atom is ρ/2 = 0.5040935580438117 in HZ measure units. Under the
hypothetical Umaru-saturating profile, the two HZ endpoint penalties
σE + 2σC account for the ENTIRE available gap γ − γ₀ exactly (equation
(2) of PR #40). There is no positive margin for a new bound from the
direct HZ comparison. Recorded as CLOSED in VARIABLE-CUT-PIN.md. The
scalar Q(0) route (1+b vs √(1+b)) is closed with it and is not pursued
further. This does not rule out an additional independent obstruction to
realizing the profile — that is the subject of §§2–7 below.

## 1. Established obstruction, killed relaxation, amplification target

Read firsthand (local git objects; both embedded audits re-run firsthand,
outputs reproduced exactly — see §8).

**Established (PR #38, commit e100e95, "Quantify inverse saturation loss
via finite-scale endpoint budget", file HZ-QUANTITATIVE-INVERSE-PENALTY.md;
first-cell obstruction pinned at 03967b0):** exact saturation of the fixed
HZ certificate is impossible. The first-cell inverse forces endpoint mass
c ≈ 0.7126066 per end (HZ-FIRST-CELL-INVERSE.md: c ≈ 0.7126066049873694
in row 0, all 8 rows ≈ 0.712606605) vs the profile's 1/√2 ≈ 0.7071068;
2c² ≈ 1.015616 > 1 against the cluster budget Σα² ≤ 1. The quantitative
penalty makes it explicit: with α = 71/100, t = 1/100000, s = 3/1000, the
finite deletion inequality forces at least one endpoint strip of radius
⌊tN^{3/4}⌋ to contain fewer than ⌊αN^{1/4}⌋ marks (left constant
(1−t/s)2α² = 1.00483933… vs right 1.002889: contradiction), and the
first-cell residual gives liminf N^{1/4}V ≥ 1.7051e-12, hence limsup c_N ≤
γ − 8.5255e-13. The embedded audit reproduces a = 1.3225455746939083,
b = 0.6721449458657326, h₀ = 1.4027292551219062, A₀ numerator
5926267718573141515396539138048 over 10³⁵, all eight first-cell ratio
checks pass. The loss η ≥ 8.5255e-13 is positive but ~7 orders of
magnitude below the gap: it does not improve the registered coefficient
2√2/3.

**Killed (PR #38 branch head 3a409af, HZ-MULTICELL-RELAXATION-BARRIER.md
§2):** the finite multi-cell QCQP relaxation — Φ(x) variance residual +
Ψ(x) cover slack + window constraints ‖S_J x − J‖₂² — admits a rational
witness (renewal-profile cell averages, rounded to 10⁻⁶) with Φ <
15/10⁶ (actual 0.000014635242417), Ψ < 7/10⁶ (actual 0.000006628298857),
sum ≈ 0.000021263541274 < γ − c₀ ≈ 0.000028337666130, worst window ratio
0.999989800013362 at J = 1. The embedded audit reproduces all of these
numbers exactly (K = 768, min numerator 503892, first 12 numerators
64774622, 503892, 507812, 511762, 515743, 519755, 523799, 527873, 531980,
536118, 540289, 544492; last four 1000004). The relaxation's minimum is
below the gap: it captures ≈75% of the gap and leaves a shortfall of
≈7.1e-6. **Do not pursue the finite multi-cell QCQP relaxation as a
standalone improvement route.** It is killed as a proof strategy, not as
a feasible Sidon set, and it does not refute inverse rigidity, the
first-cell nonattainment result, or the registered bound.

**Amplification target.** The loss must be amplified from η ≥ 8.5255e-13
(first cell) — or from the relaxation's ≈2.13e-5 — past γ − γ₀ ≈
2.8337666e-5. The remaining ≈7.1e-6 (≈25% of the gap) must come from the
§3 reductions of the barrier note: (A) phase-resolved transfer, (B)
shared missing-difference measure, (C) bulk compatibility. Burner (e) has
the lead on the formulation; §7 below records exactly what this note
contributes to each reduction and what it does not attempt.

## 2. Realizability pin: the exact statement

**Definition (benchmark-saturating sequence).** A sequence (A_N) with A_N
Sidon in [0, N−1] and |A_N| = √N + (γ₀ + o(1))N^{1/4}, γ₀ = 2√2/3.

- **(E) Endpoint profile** (BOUNDARY-RENEWAL-INVERSE.md): the endpoint
  empirical measures converge vaguely at scale M ~ √2 N^{3/4} to
  ν = (1/2)dU; each end has (1/√2 + o(1))N^{1/4} points in a strip of
  width s_N = o(N^{3/4}), and s_N ≥ (1/2 − o(1))√N.
- **(M) Middle hyperuniformity** (BULK-CLUSTER-BUDGET.md + PR #40 §5,
  consequences of HZ saturation + the cluster budget Σα² ≤ 1): with
  T_N = A_N ∖ (L_N ∪ R_N), (i) holes_{A_N}(h) = o(√N) for every
  h = o(N^{3/4}); (ii) the number of pairs between L_N ∪ R_N and T_N of
  distance ≤ h is o(√N); (iii) every interval of width O(h) contains
  o(N^{1/4}) points of T_N.
- **(S) Saturated short-difference packing:** Δ(A_N) covers [1, h] except
  o(√N) values, for every h = o(N^{3/4}). (Given (E)+(M), (S) is the
  conjunction's content: endpoint-internal differences supply
  (1/2+o(1))√N values, cross pairs o(√N), so the middle must supply the
  rest.)

**Trimmed version (B)** (PR #40 §5): at N = v = m(m−1)+1, deleting k−m
points of T_N gives B with |B| = m, and for every h = o(m^{3/2}),

    P_B(h) = (1/2+o(1))m,   Z_B(h) = o(m),

while globally Z_B = P_B ≥ (1/2−o(1))m (CYCLIC-DEFECTS.md §5). The missing
cyclic classes escape to d > h for every microscopic h.

**Target obstruction theorem (what would suffice).** Under (E)+(M)+(S) —
or under the trimmed endpoint hypotheses on B alone — prove Z_B(h) ≥ c·m
for some h = o(m^{3/2}) and some c > 0. That contradicts Z_B(h) = o(m)
and rules out saturation. PR #40 §6 already records that such a proof
must use structural constraints beyond the balance/variance identities.
§§3–6 below say exactly which such constraints exist, which fail, and
what remains.

## 3. New exact endpoint lemmas

Work at matched modulus v = m(m−1)+1 with B Sidon, |B| = m. Let L =
B ∩ [0, s), R = B ∩ (v−s, v), R′ = {v − r : r ∈ R} ⊂ (0, s], with
2s < v. Let Σ = L + R′ = {ℓ + r′}. All three lemmas below are exact
finite statements; the replay (§8, part A) checks the first two on all
Sidon subsets of [0, 7) and [0, 13) at every strip width.

**Lemma O (overlap).** |L ∩ R′| ≤ 1.

*Proof.* Suppose t₁ < t₂ both lie in L ∩ R′. Then {t₁, t₂} ⊂ L is a pair
with positive difference t₂ − t₁, and {v−t₂, v−t₁} ⊂ R is a different
pair with the same positive difference (v−t₁) − (v−t₂) = t₂ − t₁. Two
distinct pairs of a Sidon set cannot share a positive difference, and
the pairs are disjoint because 2s < v. ∎

So the two endpoint clusters are essentially disjoint from each other's
reflection; the overlap parameter is O(1), not O(√m). (The profile gives
only marginal distributions and does not control this; the lemma is a
pure Sidon consequence.)

**Lemma Σ-distinct (sums).** |Σ| = |L|·|R|: all sums ℓ + r′ are distinct.

*Proof.* ℓ₁ + r′₁ = ℓ₂ + r′₂ gives ℓ₁ − ℓ₂ = r′₂ − r′₁ = r₁ − r₂. If
ℓ₁ ≠ ℓ₂, then |ℓ₁ − ℓ₂| = |r₁ − r₂| > 0 is a positive difference
realized by an L-pair and by a distinct R-pair, contradicting Sidon. ∎

Hence |Σ| = (1/2 + o(1))m under the profile hypotheses, with Σ ⊂ [0, 2s).

**Lemma Σ-containment (asymptotic).** For every h = o(m^{3/2}),
|Σ ∩ [0, h] ∖ Δ(B)| = o(m): all but o(m) of the seam sums are
differences of B.

*Proof sketch (from PR #40 §5, (4)).* C_B(h) counts d ≤ h with v−d ∈
Δ(B). The L×R pairs give distinct differences v − (ℓ+r′) for
(ℓ, r′) ∈ L×R′, i.e. d ∈ Σ; non-L×R seam pairs number o(m) by (iii),
since the strips [0, h), (v−h, v) contain at most |L| + o(√m) and
|R| + o(√m) points of B. Hence C_B(h) = |Σ ∩ [0, h]| + o(m), and
C_B(h) = (1/2+o(1))m = |Σ| + o(m), so all but o(m) of Σ lies in [0, h].
P_B(h) = (1/2+o(1))m counts d ≤ h with both d, v−d ∈ Δ(B); since
P_B(h) = C_B(h) − o(m), all but o(m) of those d-values — hence all but
o(m) of Σ ∩ [0, h] — lie in Δ(B). ∎

In words: the seam duplication P_B(h) ≈ m/2 is equivalent, given
C_B(h) ≈ m/2, to the rigid sumset statement that the endpoint sumset
must be contained in the difference set. This is the phase-exact form
of the defect escape: it is a statement about exact integer positions,
not cell averages.

## 4. Saturation lemmas: no obstruction from the standard identities

Each lemma is conditional on the §2 hypotheses (via PR #40 §5). Each
shows the corresponding identity is exactly saturated by the profile, so
it cannot supply the target obstruction theorem.

**Lemma V (variance saturation).** For every H with 2s ≪ H ≪ m^{3/2},
with J the cyclic interval of length 2s containing both strips,

    Var(H) := Σ_c (X_c − mH/v)² = (2 + o(1))mH,

of which the H − 2s + 1 windows containing J contribute (2 − o(1))mH;
all other windows contribute o(mH) in total.

*Proof.* Def(H) = Σ_{d<H}(H−d)(r_B(d)−1). All (1/2+o(1))m duplicated
classes lie at d ≤ h′ for h′ with 2s ≪ h′ ≪ H, contributing
(1/2+o(1))mH; missing classes below H number Z_B(H) = o(m),
contributing o(mH). Hence Def(H) = (1/2+o(1))mH and the variance
identity (§3 of CYCLIC-DEFECTS.md, matched modulus) gives Var(H) =
(2+o(1))mH. Each J-window has X_c ≥ (√2−o(1))√m against mean μ = H/m =
o(√m), contributing ≥ (2−o(1))m; there are (1−o(1))H of them. ∎

Consequence: the middle windows are hyperuniform in aggregate — forced
by the defect distribution, not contradictory to it. The variance
identity is saturated, not violated.

**Lemma F (Fourier flatness).** At matched modulus, exactly,

    Σ_{χ≠1} |B̂(χ)|⁴ = (m−1)²(v−1) + 4vZ_B.

*Proof.* Let f(d) be the cyclic autocorrelation. Then f(d) = r_B(min(d,
v−d)) for d ≠ 0, f(0) = m, and Σ_d (f(d)−1)² = (m−1)² + 2(Z_B + P_B) =
(m−1)² + 4Z_B since Z_B = P_B. Parseval with f̂(χ) = |B̂(χ)|² and
m² − v = m − 1 gives the claim. ∎

With Z_B = (1/2+o(1))m, the sum is (m−1)²(v−1) + (2+o(1))vm. The flat
spectrum (|B̂(χ)|² = m−1 for all χ ≠ 1) gives (v−1)(m−1)²; the relative
excess is 4vZ_B/((v−1)(m−1)²) = (2+o(1))/m → 0. The fourth moment is
flat to relative error O(1/m): no Fourier obstruction at this level.
(Replay §8, part B1 verifies the identity to ≤7.6e-15 relative error on
all fixtures; the excess 4vZ_B is exact there.)

**Lemma T (middle variance is consistent).** Let T = B ∖ (L ∪ R),
|T| = m − √2√m + o(√m). For H with 2s ≪ H ≪ m^{3/2},

    Var_T(H) = 2√2·H²/√m + 2Σ_{d∈EI} d − √2√m·H + o(mH),

where EI is the set of endpoint-internal differences (|EI| =
(1/2+o(1))m, all ≤ s). In particular Var_T(H) ≥ 0 is automatic: the
cardinality-correction term 2√2H²/√m dominates the −√2√m·H shortfall
throughout H ≫ m, and no lower bound on Σ_{EI} d is forced.

*Proof.* Use the general-form variance identity for T (CYCLIC-DEFECTS.md
§3, unmatched cardinality): the correction is
H²[1 − (|T|²−|T|+1)/v] = 2√2H²/√m + o(mH), since
v − (|T|²−|T|+1) = 2√2m^{3/2} + O(m). The defect term is
2[Σ_{d∈Δ(T),d<H}(H−d) − H(H−1)/2] + o(mH); Δ(T) covers all but o(m) of
[1,H) ∖ EI, so the bracket is −(m/2)H + Σ_{EI} d + o(mH). The
(|T|−1)H term supplies (m−√2√m)H. Adding up gives the formula. ∎

Consequence: the second-moment bulk computation is consistent with the
profile — bulk compatibility (reduction (C)) cannot be obtained from the
window variance alone; it needs the hole measure coupled in (§7).

## 5. Falsified route: the reflected set S is not Sidon

The most natural attempt to convert Lemmas O and Σ-distinct into a
strip-width obstruction was: S = L ∪ R′ ⊂ [0, s] should be Sidon, and
then the Sidon interval bound would force s ≥ (1−o(1))m elementarily
(C(|S|,2) ≤ s) or s ≥ (2−o(1))m classically. **This is false.** The
signed cross differences ℓ − r′ ≈ −v are far apart, but the positive
differences |ℓ − r′| < s collide: |ℓ₁ − r′₁| = |ℓ₂ − r′₂| with opposite
signs is equivalent to ℓ₁ + ℓ₂ = r′₁ + r′₂, which Sidon does not
forbid. Exact census (replay §8, part A3): over all Sidon A ⊂ [0, v),
v ∈ {7, 13}, at every strip width (4179 cases), S is Sidon in only
1841/2342 cases with |S| ≥ 2 — 501 violations. Smallest |S| ≥ 4
violation: v = 13, A = {0, 1, 3, 7}, s = 6, S = {0, 1, 3, 6} with
3 − 0 = 6 − 3. The q = 7 fixture B = {0, 2, 7, 25, 39, 52, 55, 56},
s = 8, gives S = {0, 1, 2, 5, 7} with 2 − 1 = 1 − 0. The reflection
route to a strip-width bound is dead; the error was confusing signed
cross differences with absolute ones. Lemma O (|L ∩ R′| ≤ 1) survives —
it uses only D_L ∩ D_R = ∅ — but it does not make S Sidon and does not
by itself bound s beyond the note's s ≥ (1/2−o(1))m.

## 6. Bottled obstruction

The target obstruction theorem of §2 is **not** proved, and no
inequality in the balance / generalized window variance (any scale) /
cluster budget / HZ energy / Fourier–Parseval family can prove it: §§3–4
show each is exactly saturated by the profile (variance: Lemma V; fourth
moment: Lemma F; middle second moment: Lemma T; cluster budget: the two
endpoint clusters spend Σα² = 1/2 + 1/2 = 1 exactly; HZ endpoint
penalties: PR #40 equation (2) exhausts the gap exactly). The counting is
consistent with the profile at every scale: the middle's difference
ledger [1, h] = EI ⊔ E_cross ⊔ Δ(T) ⊔ Holes has sizes (1/2+o(1))m,
o(m), h − (1/2+o(1))m, o(m), and the sumset containment (Lemma
Σ-containment) fits inside it without forcing a contradiction.

What remains — the precise gap, in order of leverage:

1. **A quantitative cluster-budget rate.** The budget gives α = o(1) for
   any third cluster, with no rate. A rate (how fast the o(1) decays, as
   a function of the window scale) would convert the middle-filling
   requirement into a counting contradiction at some scale. This is the
   most concrete missing estimate.
2. **A structural theorem on near-extremal Sidon sets beyond counting.**
   The sumset containment Σ ⊂ Δ(B) is rigid but counting-consistent. A
   theorem that Σ ⊂ Δ(B) forces a third cluster, a repeated difference at
   some scale, or a definite Σ ∩ (D_L ∪ D_R) overlap would close the
   gap. No such theorem is proved here.
3. **The full-range Frobenius gap** (Singer lane): strict microscopic
   concentration gap for widths up to o(q^{3/2}), beyond the o(q^{5/4})
   Frobenius range; its scale squeeze cannot be repaired by changing HZ
   weights (PR #40 §6).
4. **A construction.** Endpoint realizability (ENDPOINT-REALIZABILITY.md)
   shows the two profiles can coexist in a sparse Sidon set; the bulk
   size + middle filling is the open part. A construction of a
   benchmark-saturating sequence would falsify the attack outright.

No improved #30 bound is claimed, and none follows from this note.

## 7. Amplification interface: what this note gives to (A), (B), (C)

Burner (e) has the lead on the amplification formulation. This note
supports it with pinned inputs and does not duplicate its derivations:
no full-phase QCQP is derived here, no new relaxation is formulated, and
the finite multi-cell QCQP relaxation is not revisited (§1: killed).

**(A) Phase-resolved transfer.** The cell-averaged witness x in §1 has no
phase content — that is exactly the information the killed relaxation
discards. The pinned inputs that a phase-resolved transfer must respect
are phase-exact: Lemma O (|L ∩ R′| ≤ 1 — the cut phase cannot carry a
repeated point mass); Lemma Σ-distinct (the seam sums are distinct
integers — phase resolution 1, not cell width t); Lemma Σ-containment
(the phase-resolved hole measure must vanish on Σ ∩ [0, h] up to o(m) —
the sums are exact integer positions, so the containment survives phase
resolution and constrains every phase vector x(d), not only its cell
average). The within-cell Jensen loss in (A) is additional to Φ; whether
it recovers the missing ≈7.1e-6 against the renewal-profile witness is
the formulated problem, not a claim here.

**(B) Shared missing-difference measure.** Pinned ledger for every
h = o(m^{3/2}): [1, h] = EI ⊔ E_cross ⊔ Δ(T) ⊔ Holes with sizes
(1/2+o(1))m, o(m), h − (1/2+o(1))m, o(m). The HZ defect
D = Σ_{d∉Δ(A)} C(d) and the boxcar deficits 2Σ_{d<h}(h−d)1_{d∉Δ(A)} are
integrals against the SAME hole indicator 1_{d∉Δ}; the containment says
that indicator vanishes on Σ ∩ [0, h] up to o(m) exceptions
(Σ-avoidance). Distinction to keep exact: Z_B(h) = o(m) counts missing
*cyclic* classes (d and v−d both absent); holes_B(h) = o(m) counts
missing *integer* holes; the escape is about the former and the HZ
defect D about the latter — do not confuse the matched-modulus cyclic
count with short integer holes. The bridge between them is the seam
count C_B(h) = (1/2+o(1))m. What is not done here: pinning the exact
interpolation coefficients coupling C(d) to triangular weights — that is
the (B) derivation itself.

**(C) Bulk compatibility.** Lemma T is the second-moment bulk
computation: the bulk CAN absorb the residual variance (the cardinality
correction 2√2H²/√m dominates), so a bulk-compatibility obstruction
cannot come from the window variance alone — it needs the common hole
measure of (B) coupled in, or a certified filter/frame inequality
relating residual bulk boxcar energy to the HZ projection residual. That
coupling is the concrete missing lemma named in the barrier note's §3;
it is not established here.

## 8. Replay

`python3 realizability-replay.py` (stdlib only; `realizability-run.log`):

- A1/A2: 4179 (Sidon A, strip s) cases, v ∈ {7, 13}: max |L ∩ R′| = 1;
  |L + R′| = |L|·|R| in all cases.
- A3: S Sidon in 1841/2342 cases with |S| ≥ 2 (501 violations); q = 7
  fixture S = {0, 1, 2, 5, 7} not Sidon (2 − 1 = 1 − 0).
- A4: PR #40 §5 inequalities Z_B(h) ≤ holes_B(h) and
  C_B(h) − holes_B(h) ≤ P_B(h) ≤ C_B(h) hold for all h on the
  matched-modulus fixtures (perfect q = 2, 3; concentrated q = 4, 5, 7) —
  new coverage beyond trim-replay.py's [0, 6], [0, 12]. Defect balance
  Z_B − P_B = (v−1)/2 − C(m,2) and Z_B = P_B hold (q = 4: 3; q = 5: 4;
  q = 7: 9 — above m/2, small-q noise as in CYCLIC-DEFECTS.md §8).
- A5: generalized window variance identity exact (integers) at
  H ∈ {2, 3, m, 2m, (v−1)/2} on all fixtures (correction term 0 at
  matched modulus).
- B1: Fourier–Parseval identity to ≤7.6e-15 relative error on all
  fixtures; excess over flat exactly 4vZ_B.
- B2: variance decomposition on concentrated fixtures — defect/(mH) =
  0.622–0.794 and J-window share 9–14% at q ≤ 7, vs the asymptotic
  1/2 and ~100% of Lemma V: the identities hold exactly, but the o(1)
  terms are not small at q ≤ 7, so B2 illustrates the mechanism; it is
  not evidence for the asymptotic rates, which are written proofs.

`python3 pr40-replay-verify.py` (stdlib only; `pr40-replay-verify.log`):
exact (a, b); Decimal cancellation to 1.45e-60; R(d) = d/2 to ≤7.2e-10;
first mass −0.166666666519 vs −1/6; kernel identity (1) for uniform K to
+8.3e-17. The all-8-cert-kernels check of (1) was run separately with a
numpy quadrature over the full kink breakpoint set {kρ + i/m}: per-kernel
diffs ≤ 8e-16.

PR #40's own scripts were also re-run firsthand (§0.1); the barrier and
first-cell embedded audits were extracted from the notes and re-run
firsthand (§1). No Lean build was attempted; no axiom audit performed.
