# Quantifier / owner bridge — Collatz + Erdős 517 + 257 + 1201

Labels: **PURE** = Lean exit 0, standard axioms, exact statement below.
**CLAIM/written** = as supplied in task context, not re-verified here.
Clone inherits the proof *plan*, never the status. No resolution claimed
for any front. This file certifies only the abstract quantifier shape.

## 1. The one shared bridge lemma shape (PURE, `QuantifierBridge.lean`)

> **Owner–location–quantifier bridge.** Let `P : Nat → Prop` be
> "owner `n` is discharged". If
> `∀ n, ¬P n → ∃ m, m < n ∧ ¬P m`
> — every bad owner exports badness to a **location-pinned** witness
> `m` (produced for *this* `n`, not merely existing somewhere) with
> **strict** descent `m < n` — then `∀ n, P n`.
> (`descent_closes`; axioms `propext, Classical.choice, Quot.sound`.)

The three load-bearing quantifiers, each proved sharp in the same file:

| Weakening | Why it can never close a front | PURE witness |
|---|---|---|
| `m ≤ n` instead of `m < n` | vacuous: export each owner to itself (crossing *at* parent rank; clock that doesn't tick); 2-cycles allowed | `nonstrict_export_vacuous` (no axioms) |
| `∀ N, ∃ n ≥ N, P n` instead of `∀ n, P n` | density / subsequence / liminf-existence data is "good somewhere", not "good at this owner" | `somewhere_not_everywhere` (parity) |
| aggregate `sumTo a N ≤ B+1 ∀N` instead of `a k ≤ B` | one spike owner carries the whole budget; average control ≠ pointwise at a named owner | `aggregate_not_pointwise` (spike at `k`) |
| limsup data for a liminf goal (or vice versa) | unbounded spikes coexist with infinitely-often zero | `spikes_coexist_with_zeros` |

Reading rule for every front: a result crosses the bridge only if it
supplies, **for every bad owner**, a witness pinned to that owner with
strict descent or a uniform bound *at that owner*. Anything
density/subsequence/aggregate/`≤` is, by the table, provably
insufficient *as stated* — it must be upgraded, not cited harder.

## 2. Per-front instantiation: crossed vs still to prove

Owner assignments below are the proposed clone plan; front facts are
CLAIM/written per task context unless marked PURE above.

| Front | Owner `n` / `P n` (proposed) | Hypotheses crossed (supplied context) | Still to prove (the unpaid quantifier) |
|---|---|---|---|
| **Collatz** | owner = survivor / rank class; `P` = paid path to lower rank | StepOn 49/49; `R_newFin` recursion exact; mirror/clock obstruction (PR93); substitution–Mahler written + Lean finite core (PR95) | For **every** bad survivor, an actual-orbit, location-pinned child with rank **strictly** below parent (license/clock flip), at unbounded depth. Residue coverage (density) and `≤`-crossings are exactly sharpness rows 1–2: insufficient. |
| **Erdős 517** | owner = scale/index of candidate extremal; `P` = ratio bound holds at that owner | Fejér variant unconditional (variant only, main open); liminf-ratio dichotomy + finite-fiber anti-decay (PR36) | Main statement: uniform bound for **every** owner/sequence, not a Fejér subsequence. Finite-fiber anti-decay must be turned into strict export/uniform control at each owner; liminf-vs-limsup confusion is sharpness row 4. |
| **Erdős 257** | owner = scale at which a prime factor is isolated; `P` = isolation pinned at that scale | prime-pair written claim audit-clean; Lean core pure | Green–Tao import gives prime patterns *somewhere* (density/AP existence = sharpness row 2) — still gated: moment/Ramsey/CRT must pin the pair to the **exact owner/location** the argument consumes, for every required scale. Import ≠ instantiation. |
| **Erdős 1201** | owner = `n` pointwise; `P n` = bound at `n` | Chojecki liminf reading CLAIMED; Tao density objection | Density/almost-all control does not imply the pointwise/liminf statement (sharpness rows 2–3, PURE). Still: pin the exact quantifier in the statement, then prove it at every owner. Same lesson exported to 460: density ≠ pointwise. |

## 3. Kill list (dead as stated; do not revive without a quantifier upgrade)

1. **Collatz:** more residue/density coverage, `≤`-rank crossings, or
   clock arguments without a strict tick — killed by rows 1–2.
2. **517:** citing the Fejér variant or finite-fiber anti-decay as
   main-statement progress without per-owner uniform export.
3. **257:** citing Green–Tao existence as if it pinned the required
   prime pair at the required location/scale.
4. **1201 (and 460):** density/almost-all bounds presented as
   pointwise or liminf results.
5. **All:** aggregate/average budgets with an unexamined spike owner
   (row 3) — always name the worst owner.

## 4. Ranked flips (one lemma that changes the outcome, per front)

1. **Collatz — license/clock strict tick:** one legal crossing with
   rank `<` parent for every survivor class (not `≤`, not somewhere).
   Highest leverage: `descent_closes` then applies verbatim.
2. **1201 — quantifier pin:** exact statement audit (liminf vs density
   vs pointwise) before any proof work; cheapest flip, kills or
   re-aims the whole lane, and the lesson transfers to 460.
3. **257 — location pinning:** moment/Ramsey/CRT lemma that converts
   Green–Tao "somewhere" into "at this owner, this scale"; without it
   the import cannot cross.
4. **517 — fiber→uniform export:** finite-fiber anti-decay upgraded to
   a per-owner strict/uniform bound; until then Fejér stays a variant.

## 5. Evidence

- `QuantifierBridge.lean` — core-only (no Mathlib), 5 theorems +
  spike-sum lemmas, zero `sorry`.
  `ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 ~/.elan/bin/lean -DwarningAsError=true QuantifierBridge.lean`
  → exit 0. Axioms: `descent_closes` = standard three;
  `nonstrict_export_vacuous` = none; others ⊆ {`propext`, `Quot.sound`}.
- `check_quantifier.py` — positive + falsifier + boundary controls
  (spike boundaries `N=k`/`N=k+1`, `B=0`, `k=0`; `≤`-cycle; parity;
  spikes/zeros), explicit `check()` so it survives `python3 -O`.
