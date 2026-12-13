/-
Bridge everything toward unconditional resolution — universal core.
Core-only Lean 4.36.0, no Mathlib. Masses Nat-scaled (common
denominator). One spine, seven fronts (460 / Sidon30 / Collatz /
153 / 517 / 257 / 1201): total charge splits into budget-priced
mass plus excess; excess is where owner location, multiplicity,
delay, and quantifier gaps live. Analytic content stays in named
hypotheses. Clone inherits the plan, never the status.
-/

namespace UniversalBridge

/-- Sum of Nat masses. -/
def massSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + massSum xs

/-- Excess of charges `hs` over `T` times budgets `bs`, pointwise
truncated: sum_a (H_a - T * b_a)_+ . This is the 460 excess lemma's
finite shape; Sidon anchored budget and Collatz paid-edge cost are
the same shape with different `bs`. -/
def excessSum (T : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | h :: hs, b :: bs => (h - T * b) + excessSum T hs bs

/-- THE SPINE (charge = budget + excess): for equal-length charge
and budget lists, total charge ≤ T * total budget + total excess.
Every front's flip lemma is a bound on one of the two RHS terms:
460 excess = o(log Y); Sidon excess over |S|W at profile demand;
Collatz excess = unpaid rank over parent budget (strict). -/
theorem charge_le_budget_add_excess (T : Nat) :
    ∀ hs bs : List Nat, hs.length = bs.length →
      massSum hs ≤ T * massSum bs + excessSum T hs bs
  | [], [], _ => by simp [massSum, excessSum]
  | h :: hs, b :: bs, hlen => by
      have ih := charge_le_budget_add_excess T hs bs (by simpa using hlen)
      simp only [massSum, excessSum]
      have hmul : T * (b + massSum bs) = T * b + T * massSum bs :=
        Nat.mul_add T b (massSum bs)
      omega
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- Transfer corollary (460 shape): if total charge is large
(≥ L, e.g. ≍ log Y prime mass) and excess is small (≤ E), then
budget mass is forced large: L ≤ T * budget + E. With T = sqrt(log Y)
and E = o(log Y) this is M(Y) >> sqrt(log Y), modulo scaling. -/
theorem budget_forced_of_charge_and_small_excess {T L E : Nat}
    {hs bs : List Nat} (hlen : hs.length = bs.length)
    (hcharge : L ≤ massSum hs) (hexcess : excessSum T hs bs ≤ E) :
    L ≤ T * massSum bs + E := by
  have h := charge_le_budget_add_excess T hs bs hlen
  omega

/-- Dichotomy (owner multiplicity/delay wall): if budget mass is
small (T * budget + E < L ≤ charge) then excess must exceed E.
Bounded middle therefore forces large excess somewhere: many
primes per owner or delayed acquisition. No third hiding place. -/
theorem excess_large_of_budget_small {T L E : Nat}
    {hs bs : List Nat} (hlen : hs.length = bs.length)
    (hcharge : L ≤ massSum hs)
    (hsmall : T * massSum bs + E < L) :
    E < excessSum T hs bs := by
  have h := charge_le_budget_add_excess T hs bs hlen
  omega

/-- Certificate interface (153 shape, Sidon promotion test):
if a statistic splits as constant + nonnegative certificate mass,
it is bounded below by the constant. The mathematics is entirely
in producing the split with anchored (location-sensitive) data;
translation-invariant splits are the blind class (Sidon kill). -/
theorem lower_bound_of_certificate {f c q : Nat} (h : f = c + q) :
    c ≤ f := by omega

/-- Strict paid edge (Collatz shape): crossing at exactly parent
rank is unpaid. If every edge on a path costs < R then path max
cost < R; a single edge at R breaks it. Finite shadow of the
license lemma: budget check is strict, equality is excess. -/
theorem equal_rank_unpaid {R : Nat} (_hR : 0 < R) :
    ¬ (R < R) ∧ R - R = 0 ∧ (R + 1) - R = 1 := by omega

/-- Quantifier guard (1201 lesson, 517 liminf face): pair-average
exactly 1 at every scale is compatible with zeros infinitely
often. Averaged/density input never closes a pointwise target;
the pointwise quantifier is a separate hypothesis to earn. -/
def altSeq (n : Nat) : Nat := 2 * (n % 2)

theorem altSeq_pair (k : Nat) :
    altSeq (2 * k) + altSeq (2 * k + 1) = 2 ∧ altSeq (2 * k) = 0 := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  simp [altSeq, h1, Nat.mul_mod_right]

/-- Owner location matters (Sidon homometric shadow, 460 anchored
charge): same charge multiset, different anchor weights, different
weighted sum. Lag/total statistics cannot see this; anchored can. -/
def weightedSum : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, x :: xs => w * x + weightedSum ws xs

theorem owner_location_matters :
    weightedSum [1, 0] [3, 5] ≠ weightedSum [1, 0] [5, 3] := by decide

/-- Controls: positive / falsifier / boundary. -/
example : massSum [5, 1] ≤ 2 * massSum [2, 2] + excessSum 2 [5, 1] [2, 2] :=
  charge_le_budget_add_excess 2 [5, 1] [2, 2] rfl
-- falsifier: constant-1 transfer fails when excess is dropped (Y=37 shape)
example : ¬ (massSum [10] ≤ 1 * massSum [3]) := by decide
example : excessSum 1 [10] [3] = 7 := by decide
-- boundary: zero budget, zero charge, T = 0
example : excessSum 0 [0, 4] [9, 9] = 4 := by decide
example : massSum [] = 0 ∧ excessSum 5 [] [] = 0 := by decide

#print axioms charge_le_budget_add_excess
#print axioms budget_forced_of_charge_and_small_excess
#print axioms excess_large_of_budget_small
#print axioms lower_bound_of_certificate
#print axioms altSeq_pair
#print axioms owner_location_matters

end UniversalBridge
