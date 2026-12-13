# Erdős 460 — bridge spine: excess / APR / owner-location

Labels: **PURE** = Lean exit 0, standard axioms only · **WRITTEN** = paper argument, not Lean-checked · **COMPUTATIONAL** = finite checked computation · **CONDITIONAL** = implication with named unproved inputs · **OPEN** = not proved anywhere here. Clone inherits the plan, never the status. No resolution or novelty is claimed in this file.

## 1. The sharpest exact bridge statement (CONDITIONAL)

Notation (as given): `Y` large; owners `a ∈ A_Y` (escape-window/CRT-mask owner set, PR43); charge `H_a`; threshold `t_a(Y) := sqrt(log Y)/a`; excess
`Exc(Y) := Σ_{a∈A_Y} (H_a − t_a(Y))_+`; `M(Y)` the target quantity, with the given forcing implication: `Exc(Y) = o(log Y)` forces `M(Y) >> sqrt(log Y)` (WRITTEN, taken as input here, not re-derived).

Partition the owners by APR coverage (PR50: APR obstruction lives beyond BV):
`A_Y = A_APR(Y) ⊔ A_esc(Y)`, where `A_APR(Y)` = owners whose charge an APR-type argument can bound, `A_esc(Y)` = the rest (escape owners).

**Bridge statement.** Assume the APR per-owner bound in summable form:

> (APR-sum) `Σ_{a∈A_APR(Y)} (H_a − t_a(Y))_+ = o(log Y)` as `Y → ∞`.   [OPEN — beyond BV, PR50]

Then, exactly, with no loss beyond the partition:

> **(B1)** `Exc(Y) = o(log Y) + Σ_{a∈A_esc(Y)} (H_a − t_a(Y))_+`.
>
> **(B2) Quantified dichotomy.** For every `ε > 0` there exists `Y₀(ε)` such that for every `Y ≥ Y₀(ε)`, at least one of the following holds:
> - (i) `Exc(Y) ≤ ε·log Y` — excess is small at scale `ε`; or
> - (ii) escape excess is located: `Σ_{a∈A_esc(Y)} (H_a − t_a(Y))_+ ≥ (ε/2)·log Y`, and moreover there exists a single escape owner `a ∈ A_esc(Y)` with
>   `(H_a − t_a(Y))_+ ≥ (ε·log Y) / (2·|A_esc(Y)|)` (when `A_esc(Y)` is nonempty; if it is empty, (i) holds for all large `Y`).
>
> **(B3) Reduction.** Modulo (APR-sum) and the given forcing implication, the unconditional conclusion `M(Y) >> sqrt(log Y)` is equivalent to the single remaining estimate
> `Σ_{a∈A_esc(Y)} (H_a − t_a(Y))_+ = o(log Y)`   [OPEN — the flip lemma, §4].

Why this is sharp: (B1) is an equality of the partition, not an inequality with slack — APR coverage buys exactly the covered excess and nothing more; every unit of excess not killed by APR is, by accounting, escape excess. (B2)(ii)'s located owner is the finite pigeonhole step formalized PURE in `ExcessBridge.lean` (`exists_owner_excess_gt`, Nat-scaled): excess beating `n·B` has an address `a` with charge `> cap + B`. There is no ownerless excess and no third regime (`owner_dichotomy`). The bridge therefore converts "prove the excess lemma" into "bound escape-owner excess" with zero analytic loss — and shows any proof that does not touch escape owners cannot close, however strong its APR/BV input.

Supporting inputs and their labels (none upgraded by this file):
- Prime mass `Σ_{p∈R_Y} 1/p ≍ log Y`: WRITTEN candidate.
- Escape window + CRT mask + Selberg tail: WRITTEN (PR43).
- `Middle.lean` four lemmas (rejected / owner_unique / transfer / light_charge), kernel replay: PURE as reported upstream; not re-verified here.
- Constant-1 transfer: **falsified** at Y13/Y37 (COMPUTATIONAL) — see kill list.
- `M(47) ∈ [1.265876, 1.265903]`: COMPUTATIONAL.
- APR obstruction beyond BV: WRITTEN (PR50); bridge-back collision theorem: WRITTEN (PR53) as reported.

## 2. PURE Lean core — `ExcessBridge.lean`

Core Lean only, no Mathlib import, Nat-scaled (charges `c_i`, uniform cap `T` = scaled threshold, `n` owners, excess `Σ (c_i − T)_+` with Nat subtraction as positive part):

- `total_le_cap_add_excess`: `Σ c_i ≤ n·T + Exc` — decomposition.
- `excess_gt_of_total_gt` / `total_le_of_excess_le`: total beating `n·T + E` forces `Exc > E` (strict; equality does not force — boundary-checked).
- `exists_owner_excess_gt`: `Exc > n·B` ⇒ ∃ owner, `c_i − T > B ∧ c_i > T + B` — owner location, the (B2)(ii) step.
- `owner_dichotomy`: ∀ owners `≤ T + B`, or ∃ owner `> T + B`. No third regime.
- `excess_le_of_forall_le`, `total_eq_cap_add_excess_of_forall_ge` (saturated ⇒ decomposition is equality, so the bookkeeping loses nothing), `excess_eq_zero_of_forall_le` (sub-cap ⇒ zero excess), `exists_owner_gt_of_total_gt` (combined corollary).
- Non-vacuity witnesses in-file: `[10,25,3]`, cap 10: total 38, excess 15, located owner 25.

This formalizes the finite bookkeeping skeleton only. It does **not** formalize `H_a`, `t_a(Y) = sqrt(log Y)/a` (non-uniform thresholds — checker verifies that shape over exact rationals, COMPUTATIONAL), prime mass, Selberg, or APR.

## 3. Checker — `check_excess_bridge.py` (COMPUTATIONAL)

Independent reimplementation; explicit `raise` everywhere, no bare `assert`, so `python3 -O` cannot strip controls. Positive: Lean witnesses recomputed; exhaustive instances (n ≤ 4, charges/cap/B in small boxes); 500 randomized instances (seed 460); 200 non-uniform-threshold instances over exact `Fraction`s (the `t_a = c/a` shape). Falsifier (must-reject): excess-free cap claim `total ≤ n·T` on `[10,25,3]` (the constant-1-transfer shape); excess bound one below truth; ownerless-excess denial; non-strict forcing at equality (`[15]`, T=10, E=5). Boundary: empty owner set, single owner at cap, unit excess with B=0, zero cap, large-B thin branch. Source hygiene: no Mathlib/native_decide/axiom/sorry in Lean code body.

## 4. Kill list + next flip lemma

**Killed (do not revive):**
1. Constant-1 transfer — falsified at Y13/Y37. Any bridge needing transfer constant exactly 1 is dead; constants must be carried explicitly.
2. Excess-free cap bound (`Σ H_a ≤ Σ t_a`) — same shape as (1); the Lean falsifier `[10,25,3]` is its finite shadow. Excess term is load-bearing.
3. BV-only APR coverage of all owners — PR50 obstruction: APR input must go beyond BV, and by (B1) even perfect APR on covered owners leaves escape excess untouched.
4. Ownerless-excess arguments — PURE-refuted: excess above `n·B` always has a located owner (`exists_owner_excess_gt`). "Excess is diffuse so ignore it" is not available; diffuse excess is bounded by `n·B` exactly (`excess_le_of_forall_le`).
5. Non-strict forcing at equality — total `= n·T + E` does not force `Exc > E` (saturated equality case). Strictness must be tracked in any `ε`-argument.
6. Status inheritance by cloning — Middle.lean/PR43/PR50/PR53 labels stay as reported; this spine upgrades none of them.

**Next flip lemma (the one lemma that changes the outcome):**

> **Escape Excess Lemma (OPEN).** `Σ_{a∈A_esc(Y)} (H_a − sqrt(log Y)/a)_+ = o(log Y)` as `Y → ∞`,
> equivalently: for every `ε > 0`, eventually escape excess `≤ ε·log Y`.

By (B3), this + (APR-sum) + given forcing = unconditional `M(Y) >> sqrt(log Y)`; and by (B2), if it fails, escape excess `≥ (ε/2) log Y` infinitely often with a located escape owner carrying `≥ ε·log Y/(2|A_esc(Y)|)` — that owner is then the concrete target for the CRT-mask/Selberg machinery (PR43) or a collision argument (PR53 shape). Sufficient weaker forms worth attacking first: (a) `|A_esc(Y)| = o(sqrt(log Y))` plus a uniform per-owner bound `H_a = O(sqrt(log Y)/a · something summable)`; (b) per-escape-owner bound `(H_a − t_a)_+ ≤ δ(Y)·log Y/|A_esc(Y)|` with `δ(Y) → 0`. Either flips (B2) to branch (i) for all large `Y`.
