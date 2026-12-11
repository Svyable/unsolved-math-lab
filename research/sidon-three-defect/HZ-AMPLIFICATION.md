# Amplification of the HZ-native inverse penalty (Erdős #30)

**Status:** draft research note. Written derivation + exact replay only.
No Lean certification is claimed, no improved Erdős #30 bound is asserted,
no novelty is claimed. Stacked on PR #38 (`research/cyclic-difference-defects`,
commit `3a409af`).

**Context.** PR #38 establishes the HZ-native inverse obstruction: exact
saturation of the fixed HZ certificate is impossible, via equality stability
plus the microscopic-cluster budget (forced endpoint mass `0.7126066` per end
vs the linear Sidon budget `1/√2 ≈ 0.7071068`; `2α² = 1.015616` vs budget `1`;
quantitative penalty `η ≥ 8.5255e-13`, see
`HZ-QUANTITATIVE-INVERSE-PENALTY.md`). The mechanism is identified; the
challenge is making its penalty **large enough — and sufficiently uniform —
to survive the continuum limit and beat the registered coefficient**.
That is the amplification problem, pinned in §1. Reduction (A) is attacked
in §§2–3 and **bottled**: the renewal profile is feasible for the
phase-resolved problem and its penalty is exactly the gap. Reductions (B)
and (C) are formulated in §§4–5 as precise open lemmas; they are the live
routes.

## 1. The amplification problem, pinned

### 1.1 Pinned numbers

The pinned certificate is `cert_m128_L6_R8.json` (same directory), i.e.
Svyable/erdos-30 commit `7a6e76d582aa4eb12bc9265c8654b1faea418239`, blob
`efd32a07e0302cf66098d815a73afeb48afb1646`: `m = 128`, `L = 6`, `R = 8`,
`K = Lm = 768`. Exact rational values recomputed from the certificate:

| quantity | value |
|---|---|
| `a` | 1.3225455746939083 |
| `b` | 0.6721449458657329 |
| `γ = √(ab)` (registered coefficient) | 0.9428373792481933 |
| `c0 = 2√2/3` (framework floor) | 0.9428090415820634 |
| **gap `γ − c0`** (the penalty that must be paid) | **2.8337666130e-05** |
| `σ = √(a/b)` | 1.4027292551219064 |
| `ρ = √(2b/a)` | 1.0081871160876235 |
| `τ = σ/m` | 0.0109588223 |

PR #40's exact identity is the baseline: with `E` the endpoint energy and
`C` the cover term, `E + 2C = b − 2ρ/3`, hence
`σ(E + 2C) = √(ab) − 2√2/3` exactly — the HZ endpoint penalties account for
the *entire* available gap. Any amplification must therefore find penalty
**beyond** the endpoint terms, or show the endpoint terms cannot be
simultaneously attained at the required uniformity.

### 1.2 Objective, constraints, success criterion

**Objective.** Maximize the forced penalty over all sequences satisfying
the constraints below, where the penalty is the liminf of the three-defect
bracket `N^{1/4}D + (N^{1/4}/2)V + N^{−1/4}B` (see `README.md`), equivalently
the relaxation lower bound `Φ + Ψ` plus any `D`/bulk terms the constraints
force.

**Constraints.**

- (C1) *Finite-scale cluster budget across multiple cells.* The endpoint
  deposit vectors `x^L, x^R`, `x = (x^L + x^R)/2`, satisfy the multicell
  window constraints
  `‖S_J x − J‖₂² ≤ J/(2τ²) + J³/2 − cJ²/τ` for `J = 1..K`
  (PR #38, `HZ-MULTICELL-RELAXATION-BARRIER.md` §3).
- (C2) *Bulk-cross difference costs.* Cross differences between endpoint
  clusters and the middle, and within the middle, are charged at their exact
  Sidon cost (disjointness of difference sets); the middle must cover all
  but `o(√N)` of the remaining short distances at intermediate scales
  (`BULK-CLUSTER-BUDGET.md`: `Σᵢ αᵢ² ≤ 1`, saturated by the two endpoint
  clusters).
- (C3) *Joint smoothing residual minimization.* The HZ projection residual
  `Φ(x) = τ Σ_r λ_r Σ_{i<K} ((p_r*x)_i − w_{ri})²` and the cover slack
  `Ψ(x) = 2τ Σ_{i<K} x_i(F_i − 1)` are minimized jointly with (C1)–(C2);
  no term may be minimized by pushing cost into a term the relaxation does
  not see.

**Uniformity requirement.** The penalty must survive the continuum limit:
it must hold uniformly over the relevant subsequences and scales, with no
exceptional scale, no non-uniform constant, and no bounded search standing
in for a theorem. A penalty that holds only at one finite scale, or only
for one subsequence, does not count.

**Success** = a penalty `> γ − c0 = 2.8337666130e-05` that survives the
continuum limit in the sense above.

**Failure** = a feasible witness (exact or numerical) with penalty
`≤ γ − c0`, or a minimum equal to `γ − c0` with the renewal profile
feasible. A bottled route is recorded with its witness, not discarded.

**Base case.** The first-cell penalty of PR #38 / `HZ-QUANTITATIVE-FIRST-CELL.md`
is `η ≈ 1.0116e-12` (explicit; `β = 7/5000`, `σ = 1/200000`, `U = 71/100`,
`κ_lo = 14027/10000`), and the finite-scale endpoint budget gives
`liminf N^{1/4}V ≥ 1.7051e-12`, hence `limsup c_N ≤ γ − 8.5255e-13`
(`HZ-QUANTITATIVE-INVERSE-PENALTY.md`). Amplification must improve on
`~1e-12` by more than seven orders of magnitude, uniformly.

**What is NOT the route.** The finite multicell relaxation alone cannot do
it: PR #38 kills it with a rational witness,
`Φ(x) ≈ 0.000014635242417`, `Ψ(x) ≈ 0.000006628298857`,
`Φ + Ψ ≈ 0.000021263541274 < γ − c0 ≈ 0.000028337666`,
largest window ratio `~0.999989800013362` at `J = 1`. Do not re-run the
killed relaxation as an improvement route. It kills only proofs claiming
the finite relaxation alone forces a large enough bound; it does not refute
inverse rigidity for actual Sidon sets, the first-cell nonattainment
result, a stronger continuous constraint, or the registered bound.

## 2. Reduction (A): phase-resolved transfer — formulation

Retain the fractional-offset population. For phase `s ∈ [0, 1)`, let
`y(s)_i` be the unsplit shifted population of the (one-sided) endpoint
measure in H units:

```
y(s)_i = m · ν^H([(i+s)/m, (i+1+s)/m)),   i = −1, …, K−1,
```

where `ν^H` is the endpoint measure in H units (`H = σN^{3/4}`) and cell
`−1` holds the atom's spillover for `s > 0`. All channels share the phase
vector; the phase increments are coupled through the single nonnegative
measure `ν^H`. Endpoint convention: `y(s)` is defined for `i ≥ −1`, with
`y(s)_q = 0` for `q < −1`.

**Transfer.** The scaled convolution on phase `s` is `p_r * y(s)` (with the
split-deposit form `p_r * x(s)` for the HZ transfer; see the replay script
for the exact tent-kernel evaluation). The exact Jensen loss is the
additional nonnegative within-cell variance

```
J = E_s[Φ(x(s))] − Φ(x̄) = τ Σ_r λ_r Σ_i Var_s((p_r*x(s))_i) ≥ 0,
Φ_full = E_s[Φ(x(s))] = Φ(x̄) + J.
```

`Ψ` is unchanged (the cover is already phase-averaged).

**Windows at non-mesh lengths.** For a window of `(J + δ)` cells, `δ ∈ [0,1)`,
ending at shifted cell `i`, the phase-`s` causal sum is

```
S_{J,δ} y(s)_i = Σ_{j=0}^{J−1} y(s)_{i−j} + δ · y(s)_{i−J},   i = −1, …, K−1,
```

and the phase-resolved window constraint is

```
2τ³ · E_s[ Σ_i (S_{J,δ} y(s)_i − (J+δ))² ] ≤ β + β³ − 2c₀β²,
β = (J+δ)τ.
```

Window ends `i = −1, …, K−1` cover all ends in `(0, K·t]`; omitting `i = −1`
would drop the atom from the `J = 1` sums (a real error: the phase `J = 1`
ratio is `0.0026` without it, `1.00000000` with it). The full-phase QCQP
is: minimize `Φ_full + Ψ` over nonnegative measures `ν^H` subject to the
window constraints above for all `(J, δ)`.

## 3. Reduction (A): attack — bottled

### 3.1 The Jensen loss is exactly the averaged shortfall

For the renewal witness `ν_ρ` (`ν_ρ([0,x]) = (ρ/2)U(x/ρ)`, `U` the renewal
function), with midpoint phases `s = (k+0.5)/S` (left-endpoint sampling has
`O(1/S)` bias; midpoint sampling converges as `1/S²`):

| `S` | `J` | `Φ_full + Ψ` | margin vs gap |
|---|---|---|---|
| 16 | 7.0464645047e-06 | 2.8310005778e-05 | −2.766e-08 |
| 32 | 7.0671997167e-06 | 2.8330740990e-05 | −6.925e-09 |
| 64 | 7.0723917743e-06 | 2.8335933047e-05 | −1.733e-09 |
| 128 | 7.0736875684e-06 | 2.8337228841e-05 | −4.373e-10 |
| 256 | **7.0740115169e-06** | **2.8337552790e-05** | **−1.133e-10** |

The averaged relaxation's shortfall (`7.0741248568e-06`) is *exactly* the
Jensen loss `J` of its own witness (`7.0740115169e-06` at `S = 256`; the
remaining `1.1e-10` is numerical error, shrinking as `1/S²`). The
phase-resolved penalty for the renewal profile recovers the exact identity
`σ(E + 2C) = γ − c0` of PR #40. **Phase resolution creates no new penalty
beyond the identity.**

Validation: `Φ_audit` reproduces exactly as `1.4635242417e-05` and `Ψ` as
`6.6282988566e-06`; cell averages of the phase point-values match `(p*x)_i`
to `~1e-7` (max `|cellavg − px| = 9.114e-08` at `S = 128, 256`).

### 3.2 The renewal profile satisfies all phase-resolved windows

Phase-resolved window ratios (32 midpoint phases), renewal profile:

| `J` | phase-resolved | audit (mesh-aligned) |
|---|---|---|
| 1 | **1.00000000** | 0.99998980 |
| 2 | **1.00000000** | 0.99998951 |
| 3 | **1.00000000** | 0.99998923 |
| 5 | **1.00000000** | 0.99998866 |
| 10 | **1.00000000** | 0.99998706 |
| 20 | 0.99999999 | 0.99998291 |
| 50 | 0.99999997 | 0.99995418 |
| 100 | 0.99999989 | 0.99988772 |
| 200 | 0.85858417 | 0.85857354 |
| 400 | 0.74795996 | 0.74795838 |
| 768 | 0.70630076 | 0.70629789 |

Non-mesh scan (`J = 0..199`, `δ ∈ {0, 1/8, …, 7/8}`): **worst ratio
`1.00000000` at `(J, δ) = (1, 0)` — no violation anywhere.** Fine-`δ` scan
(step `1/32`, `J ∈ {1,2,3,4,5,8,10,16,20,32}`): worst `1.00000000` at
`(1, 0)`. Large-`J` spot checks at `δ = 0.5`: `0.98196` (`J = 100`),
`0.99415` (`J = 128`), `0.85717` (`J = 200`), `0.74779` (`J = 400`),
`0.70627` (`J = 768`) — all below their mesh counterparts. Phase
quadrature is converged (`S = 8 → 64` changes the `J = 1` ratio only in
the 7th decimal).

The mesh ratios `0.99998…` of the audit were discretization error of the
mesh deposits; the true continuum phase-resolved ratio is **exactly 1** at
small mesh lengths: the renewal measure is an exact extremizer of the
window energy, and the bound `β + β³ − 2c₀β²` is derived from it. The
window constraints do not exclude renewal at any length, mesh or non-mesh.

### 3.3 Verdict on (A): bottled

The renewal profile is feasible for the phase-resolved problem and its
penalty is exactly the gap (to numerical error `~1e-10`). Hence the
phase-resolved minimum lies in `[2.1263541273e-05, γ − c0]`, with the upper
end attained (in the limit) by renewal. **(A) alone cannot beat the gap.**
The numerical minimization of the phase-resolved QCQP over all `ν` was not
attempted: it is subordinate to the renewal-feasibility check, and since
renewal is feasible with penalty `= γ − c0`, the minimum cannot exceed the
gap — minimization could only lower it further, which cannot help the
success criterion. Recorded here with the witness (renewal `ν_ρ`) and the
exact Jensen accounting as the bottle.

## 4. Reduction (B): shared missing-difference measure — formulation

Retain the exact deficit in `U_h` for every window `h`: a missing
difference `d < h` contributes exactly `2(h − d)` to the window energy.
All windows `h` share the **same** missing set — that sharing is the
content of (B), and it is absent from the endpoint relaxation (where each
window's deficit is free).

**Pinned objects.** Let `η` be the hole measure on lags: for a set `A` of
marks, `η` records the missing-difference mass, normalized so that the
window-`h` deficit is `∫ 2(h − d)₊ dη(d)` (with the same `N^{1/4}`
normalization as the three-defect `D`). The HZ autocorrelation is a
piecewise-linear interpolation of its mesh-lag values under block dilation,
so a finite signed combination of the same triangular weights recovers the
HZ missing-difference functional `D` on that grid; the coupling is
`D = ∫ K(h) dη(h)` for an explicit kernel `K` built from those triangular
weights. (Exact coefficients and endpoint conventions for `K` are the
remaining pinning step for (B); the triangular weights `2(h − d)` and the
sharing condition are pinned.)

**The warning (quantitative).** Merely adding a free nonnegative hole
measure still admits zero: the multicell witness satisfies the endpoint
relaxation with `η = 0` (`Φ + Ψ ≈ 2.126e-05 < γ − c0`), so (B) without a
forcing lemma adds nothing. A constraint forcing positive short-hole mass
— or an accounting for bulk residual energy — is needed.

**Open forcing lemma (B).** Exhibit a fixed positive lower bound on the HZ
`D` functional (or on the bulk residual energy) forced by the following,
uniformly over potentially extremal sequences: the local defect bound
(`LOCAL-DEFECT-BOUND.md`, burner (f): at window `H` larger than the joined
endpoint cluster but `o(q^{3/2})`, the joined cluster's `(√2+o(1))√q` marks
force at least `(1/2−o(1))q` doubled cyclic distances below `H`) plus the
four-mark pairing lemma (`FOUR-MARK-PAIRING.md`, burner (f): a short doubled
class with four distinct marks forces a second doubled class, macroscopic
when the middle marks are in the bulk; the charging map is injective) plus
the global balance `Z_B = P_B` (PR #40 §5: the missing classes lie outside
every microscopic scale). The defect splits — doubled short, missing long —
and the pairing tracks where the defect goes; the forcing lemma must convert
that tracking into a positive `D` contribution (or a bulk-energy charge) of
size comparable to the gap. Until such a lemma is proved, (B) is a
formulation, not an attack. Do not confuse the matched-modulus cyclic count
with short integer holes: the local bound counts cyclic classes, and the
translation to integer short holes is part of the lemma.

## 5. Reduction (C): bulk compatibility — formulation

The endpoint constraints charge only the first/last `K` cells. In the
relaxation the bulk (cells beyond `K`, and the middle of the interval) is
completely free: the relaxation's minimum `2.126e-05` is achieved with the
bulk carrying no constraint at all. The missing bulk contribution needed to
close the gap from the relaxation minimum is `γ − c0 − 2.126e-05 ≈
7.074e-06` — and, after (A), a bulk term must penalize renewal itself (or
exclude it), since renewal is feasible for the phase-resolved problem with
penalty exactly the gap.

**Open lemma (C) — filter/frame form.** Find explicit constants, depending
only on the certificate and uniform in the continuum limit, in one of the
following shapes (or prove no such inequality with useful constants exists,
which bottles (C)):

- (commutation) an exact identity or explicit bound for the commutator of
  the HZ channels `K_r` with the boxcar operators `B_J`,
  `‖B_J K_r − K_r B_J‖ ≤ ε(J)·‖·‖` with `ε(J) → 0` explicitly, allowing
  the bulk boxcar energy bound to transfer into a bound on the HZ
  projection residual in the bulk; or
- (frame) an inequality `Σ_r λ_r ‖(p_r*x) − w_r‖²_bulk + E_bulk(x) ≥
  c₁·‖(p_r*x) − w_r‖²_all − c₂·(endpoint terms)` with explicit `c₁, c₂ > 0`,
  where `E_bulk` is the residual bulk boxcar energy.

**The real requirement.** A bulk constraint repackaging only the smoothing
identities cannot work: renewal is the extremizer of those identities, so
its bulk residual energy is zero and it saturates the bulk window bounds
too. (C) must import genuine Sidon structure into the bulk — in
particular the exact difference-set disjointness: the middle must avoid a
*structured* set of forbidden distances derived from the endpoint
configuration (an endpoint pair and a middle pair sharing a difference
also produces two equal endpoint–middle sums), not merely find enough
unused distances in total. The form that lemma takes — a quantitative
statement that the structured forbidden set costs a positive amount in the
HZ projection or the boxcar energy, uniformly — is the open content of
(C).

## 6. What remains

Ranked by leverage:

1. **(B) forcing lemma** (§4): the live route. The tracking devices exist
   (local defect bound + pairing lemma, burner (f)); what is missing is the
   conversion of short-doubled tracking plus global balance into a positive
   `D` (or bulk-energy) lower bound of gap size, uniformly.
2. **(C) Sidon-disjointness import** (§5): the missing lemma must be a
   statement about structured forbidden distances, not a repackaging of
   the smoothing identities (renewal saturates those).
3. **(A) is closed as a standalone route** (§3): bottled with the renewal
   witness. Do not re-run phase resolution expecting a new penalty; the
   Jensen accounting is exact and the window check is complete.
4. The phase-resolved QCQP minimization over all `ν` is not recommended:
   it can only lower the minimum below the gap.

The defect constant `c*` (burner (c)) cannot be derived from (A): the
phase-resolved penalty is exactly the gap, with no positive excess. If (B)
or (C) lands a uniform positive excess, `c*` is derived from that excess.

## Appendix: computation notes (reproducibility)

Replay: `amplification-replay.py` (same directory; numpy only; ~40 s),
with the pinned certificate `cert_m128_L6_R8.json`. It reproduces the
audit (`Φ = 1.4635242417e-05`, `Ψ = 6.6282988566e-06`), the Jensen table
of §3.1, and the window ratios of §3.2, and asserts the audit values to
`1e-12`.

Bugs found and fixed during the attack (do not repeat):

- A continuum integral formula for the window ratio
  (`2σ³∫(ν^H([y,y+β_H]) − β_H)²dy / (β+β³−2c₀β²)`) was derived on paper
  but is **unvalidated and superseded**: its first version omitted the
  `y ∈ [−β_H, 0]` range where the window contains the atom (ratios off by
  `~15×`); the corrected version still overestimates by `~1%` at
  `β_H ≈ 0.7` (it reported a spurious `1.0125`). The discrete
  phase-resolved computation of §3.2 supersedes it; the continuum formula
  must not be cited.
- *Split deposits vs unsplit shifted populations.* The HZ transfer uses
  split deposits (a mass element deposits fractionally into adjacent mesh
  cells); the window sums use the unsplit shifted populations `y(s)`.
  Conflating them gives wrong window ratios (the split form spreads the
  atom and understates the `J = 1` ratio by `~100×`).
- *Window-end range.* Phase window sums must run over `i = −1, …, K−1`
  (ends in `(0, K·t]`); omitting `i = −1` drops the atom from the `J = 1`
  sums.
- *Phase sampling.* Midpoint phases `s = (k+0.5)/S` are required; left
  endpoints bias `Φ_full` by `O(1/S)`.
- *Series stability.* `U(t)` is evaluated by its defining series only for
  `t ≤ 6`; for `t > 6` use `U(t) = 2t + 2/3` (residual `~5e-7` at `t = 6`,
  decaying exponentially — `U(t) − (2t+2/3) → 0`, not `U(t) − (2t+1/3)`).
  The raw series suffers catastrophic cancellation for large `t` (terms
  `~e^t`, alternating; garbage `~1e12` at `t ~ 50`).
- Earlier in the session: a broadcasting bug inflated `Φ` `~8.5×`
  (`lam[:,None]` against a per-channel sum); an off-by-one convolution
  index (`conv[1:K+1]` instead of `conv[0:K]`). Both fixed; the replay
  asserts the audit values.
