# Charge / budget / excess bridge — fully formalized spine + instance interfaces

2026-12-12. Sven: formalize fully the charge/budget/excess bridge
(Svyable mechanism). Unifies PR #93 (one definition, merged:
`research/owner-location-charge/`) and PR #94 (bridge everything, open:
`research/bridge-unconditional/`) into one exact spine. This directory
supersedes neither front's work; it is the shared mechanism, with each
front's owed inputs named as hypotheses.

Labels exact: PURE = Lean exit 0, standard axioms, zero sorry.
CONDITIONAL = PURE theorem whose hypotheses are a front's owed inputs.
WRITTEN / COMPUTATIONAL / OPEN as marked. **No front is solved here.**
Clone inherits the plan, never the status.

## The mechanism

Sites with location, location-priced budget, charge. At price T,
`excess_T = Σ (charge − T·budget)₊`, `slack_T = Σ (T·budget − charge)₊`.
Location enters only through charge-to-budget pairing.

`ChargeBudgetExcess.lean` (core-only Lean 4.36.0, exit 0
`-DwarningAsError=true`, axioms ⊆ {propext, Quot.sound} — no
Classical.choice needed — zero sorry; 37 theorems) proves:

- **Identity (lossless):** `charge + slack = T·budget + excess`;
  spine `charge ≤ T·budget + excess`; `charge = capped + excess`,
  `capped ≤ T·budget`; transfer, dichotomy (no third hiding place),
  promotion template (charge + excess + budget bounds compose).
- **Pointwise:** excess = 0 iff pointwise within budget; slack dual;
  aggregate excess ≤ E ⟹ every site charge ≤ T·budget + E;
  excess has an address (average > k ⟹ some site > k);
  pointwise overage ≤ E ⟹ excess ≤ length·E.
- **Structure:** excess antitone / slack monotone in price; append
  splits every ledger; excess ≤ charge, equality at T = 0; uniform
  budget totals to length·W; permutation invariance.
- **Aggregation hides excess:** merging sites never increases excess;
  fully aggregated excess ≤ system excess — aggregate /
  translation-invariant tests evaluate the merged system and can miss
  all of it. **Location sensitivity:** same charge/budget multisets,
  excess 9 vs 0. Relocation (rearrangement) pairwise.
- **Strictness/quantifiers:** paid edge strict (charge = R at budget
  R−1 is excess 1); certificate split f = c + q ⟹ f ≥ c; altSeq
  pair-average 1 with zeros infinitely often (density ≠ pointwise).
- Controls: positive / falsifier / boundary by `decide`.
  Checker `check_charge_budget_excess.py` PASS `python3` and
  `python3 -O` (50,000 integer trials + 5,000 rational-price trials
  with budgets 1/a + controls; explicit raises, `-O`-safe).

## Instance interfaces + hypothesis ledgers

Each interface is CONDITIONAL: PURE composition, owed hypotheses named.
Promotion = discharging the owed column in that front's own closure.

### Erdős #460 — `inst460_transfer`, `inst460_dichotomy_address`
Sites = owner offsets a; budget = scaled 1/a; charge = scaled H_a;
T = scaled √(log Y) along primorials.
- Crossed (PURE here): transfer; dichotomy with named address owner.
- Owed (OPEN): charge ≍ log Y identification; totalBudget = M(Y)
  identification; **excess = o(log Y)** (Escape Excess Lemma; APR-sum
  beyond BV) — or bounded-middle construction paying the forced excess.
- Falsifiers in: Y=13 (per-owner H_a ≤ 1/a), Y=37 (constant-1 transfer).
  Averaged/density/limsup inputs do not discharge (altSeq guard).

### Sidon #30 Joint 2 — `instSidon_demand`
Sites = anchors s ∈ S; budget = naive W; charge = anchored demand J_s.
- Crossed: demand D ≤ |S|·W + E from demand + excess bounds.
- Owed (OPEN): uniform δ — Joint-1 profile demand exceeds naive budget
  by a fixed proportion at every large scale (anchored PSD/Gershgorin
  certificate with position-dependent data).
- Falsifier: near-extremal anchored demand under budget at every scale
  kills this route, not Joint 2. Translation-invariant tests are the
  merged system (`aggregate_not_worse`); homometric anchored 3 ≠ 2.

### Collatz — `instCollatz_paid_iff`, `strict_paid`, `equal_rank_unpaid`
Sites = path edges; budget = R−1 (parent rank R, strict); charge = cost.
- Crossed: zero excess ⟺ every edge strictly below parent rank;
  equal rank unpaid exactly.
- Owed (OPEN): uniform rule producing a genuinely new rank-paid edge
  crossing the old separating cut for every survivor. One crossing is
  added reach, not cover.
- Obstruction form: predicate preserved by every orbit step and every
  sub-rank comparison, arms opposite sides.

### Erdős #153 — `inst153_certificate`, `lower_bound_of_certificate`
Windows carry statistic f; split f = c + q per window.
- Crossed: split ⟹ every window ≥ c.
- Owed: degree-120 certificate data vendored + reflected integer
  Gershgorin checker in Lean + window-stability reduction, giving the
  liminf bound unconditionally. Currently WRITTEN + exact replay +
  Lean core elsewhere; soonest unconditional exact-variant closure.
- Falsifier: any matrix entry / margin mismatch on replay.

## What would kill the mechanism itself

A front where excess is determined by charge/budget multisets alone
(pairing irrelevant) yet the aggregate bound still fails — then the
obstruction is not owner-location. Or: the four owed columns turning
out to need unrelated mechanisms with no shared lemma beyond the
spine — then "one definition" was a naming, and this ledger should
say so. The spine alone is elementary; the claim under test is that
location-pairing is load-bearing on each front (four kills support,
do not prove).

## QA / repro

Lean first principles before prose; checker positive/falsifier/boundary;
exact-head CI only (workflow `charge-budget-excess.yml`); finite
evidence never dressed as uniform.

    elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true \
      research/charge-budget-excess/ChargeBudgetExcess.lean
    python3 research/charge-budget-excess/check_charge_budget_excess.py
    python3 -O research/charge-budget-excess/check_charge_budget_excess.py
