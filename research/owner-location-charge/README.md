# One definition to solve them all (sorta): owner-location charge

2026-12-11 22:28 CST. Sven: "one definition to solve them all (sorta)".
Labels exact: PURE = Lean exit 0, standard axioms, zero sorry.
WRITTEN / COMPUTATIONAL / CONDITIONAL / OPEN as marked.
**No front is solved by this definition.** Clone inherits the plan,
never the status. Each front earns status only by passing its
promotion test below, in its own closure.

## The definition

A charge system is a finite list of sites. Each site has a
**location**, a **budget priced by that location**, and a **charge**
actually carried there. Excess at price T:

    excess_T = sum_sites (charge - T * budget)_+    (pointwise truncated)

Location enters only through the pairing of charge to budget.
`OwnerLocationCharge.lean` (core-only Lean 4.36.0, exit 0
`-DwarningAsError`, axioms ⊆ {propext, Quot.sound}, zero sorry)
proves: the spine `charge ≤ T·budget + excess`; transfer (large
charge + small excess forces large budget); dichotomy (small budget
+ large charge forces large excess — no third hiding place);
zero excess iff pointwise within budget; **location sensitivity**
(same charge multiset, same budget multiset, excess 9 vs 0 —
multiset-only tests are blind by construction); relocation lemma
(charge on larger-budget owner never worse); certificate interface;
strict paid edge (charge = R at budget R−1 is excess 1, unpaid);
positive/falsifier/boundary controls. Independent exact checker
`check_owner_location.py` PASS under `python3` and `python3 -O`
(20,000 spine/relocation trials + controls).

## Instances — same definition, four fronts, zero status transferred

| Front | Location | Budget | Charge | Excess is |
|---|---|---|---|---|
| Erdős #460 | owner offset a | 1/a | H_a (assigned prime mass) | sum_a (H_a − T/a)_+, T=√(log Y) |
| Sidon #30 Joint 2 | anchor s ∈ S | W (naive per-anchor) | J_s = C(|A∩[s,s+W]|,2) | anchored overage vs |S|W |
| Collatz | parent, rank R | R−1 (strict) | edge/path cost | unpaid rank over parent |
| Erdős #153 | window | c (constant) | window statistic f | certificate mass Q in f = c + Q |

Why these are one definition and not an analogy: in each, a
location-blind aggregate is already known insufficient — #460
constant-1 transfer falsified at Y=37 (mandatory prime mass
1.1056… > M(37) ≤ 1.1036…), per-owner H_a ≤ 1/a falsified at Y=13;
Sidon translation-invariant quadratic tests proved blind (formal
middle fills every unspent lag; homometric pair, anchored 3≠2);
Collatz backward paid comparison buys nothing (undirected graph),
crossing at exactly parent rank unpaid; #153 Bendkule statistic is
translation-invariant, which is precisely why its certificate
machinery clones to Sidon only as anchored data. The definition
names the shared obstruction shape: **excess created by pairing
charge to location-priced budget, invisible to aggregates.**

## Promotion tests (exact; pass = status earned on that front)

- **#460.** Prove excess_{√(log Y)} = o(log Y) along primorials
  (then M(Y) >> √(log Y) by transfer, charge ≍ log Y written), OR
  exhibit n_j → ∞ with middle weight ≤ C (then dichotomy forces
  excess large — construction must pay it). Falsifiers already in:
  Y=13, Y=37 kill T=1. Averaged/density/limsup inputs do not pass
  (#1201 quantifier lesson). OPEN.
- **Sidon #30.** Anchored excess > 0 at Joint-1 profile demand:
  finite PSD/Gershgorin certificate (153 machinery, anchored data)
  proving demand exceeds budget |S|W at some scale, uniformly.
  Falsifier: near-extremal anchored demand under budget at every
  scale kills this route, not Joint 2. No ε/D-gap claimed. OPEN.
- **Collatz.** One genuinely new rank-paid edge crossing the old
  separating cut (excess 0, strict), plus a uniform rule producing
  such edges for every survivor — one crossing is added reach, not
  cover. Falsifier/obstruction: explicit predicate preserved by
  every orbit step and every sub-rank comparison, arms opposite
  sides. OPEN.
- **#153.** Vendor degree-120 certificate data + reflected integer
  Gershgorin checker in Lean + window-stability reduction, giving
  liminf f(n) ≥ 78553515076/2804263935 unconditionally in Lean.
  Falsifier: any matrix entry / margin mismatch on replay.
  Soonest unconditional exact-variant closure; currently WRITTEN +
  exact replay + Lean core (erdos-30 PR #38), not PURE end-to-end.

## What would kill the definition itself

A front where excess is provably determined by charge/budget
multisets alone (location pairing irrelevant) yet the aggregate
bound still fails — then the obstruction is not owner-location and
this definition is bookkeeping, not a bridge. Or: excess bounds on
all four fronts turning out to need unrelated mechanisms with no
shared lemma beyond the spine inequality — then "one definition"
was a naming, and the ledger should say so. The spine alone is
trivial; the claim worth testing is that location-pairing is the
load-bearing structure on each front, which the four kills above
support but do not prove.

## QA

Lean first principles before prose; checker positive/falsifier/
boundary controls; exact-head CI only; finite evidence never
dressed as uniform. Repro:

    elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true OwnerLocationCharge.lean
    python3 check_owner_location.py && python3 -O check_owner_location.py
