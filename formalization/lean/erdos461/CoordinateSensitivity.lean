import Std

namespace Erdos461

/-- Product of the changed coordinates used by a threshold observable. -/
def coordinateProduct (coordinates : List Nat) (factor : Nat → Nat → Nat)
    (position : Nat) : Nat :=
  match coordinates with
  | [] => 1
  | p :: ps => factor p position * coordinateProduct ps factor position

/-- Sum of exact coordinate-support sizes; overlaps are charged separately. -/
def coordinateBudget (coordinates positions : List Nat)
    (support : Nat → Nat → Bool) : Nat :=
  match coordinates with
  | [] => 0
  | p :: ps => positions.countP (support p) + coordinateBudget ps positions support

/-- Whether at least one changed coordinate can affect this position. -/
def coordinateSupport (coordinates : List Nat) (support : Nat → Nat → Bool)
    (position : Nat) : Bool :=
  match coordinates with
  | [] => false
  | p :: ps => support p position || coordinateSupport ps support position

private theorem countP_or_le (positions : List Nat) (P Q : Nat → Bool) :
    positions.countP (fun i => P i || Q i) ≤ positions.countP P + positions.countP Q := by
  induction positions with
  | nil => simp
  | cons i positions ih =>
    simp only [List.countP_cons]
    cases hp : P i <;> cases hq : Q i <;> simp_all <;> omega

/-- A finite union costs at most the sum of its coordinate supports. -/
theorem coordinateSupport_count_le_budget (coordinates positions : List Nat)
    (support : Nat → Nat → Bool) :
    positions.countP (coordinateSupport coordinates support) ≤
      coordinateBudget coordinates positions support := by
  induction coordinates with
  | nil => simp [coordinateSupport, coordinateBudget]
  | cons p ps ih =>
    have h := countP_or_le positions (support p) (coordinateSupport ps support)
    simp only [coordinateSupport, coordinateBudget]
    omega

/-- Outside the union of changed-coordinate supports, the product is unchanged.
No positivity or primality hypotheses are required for this identity. -/
theorem coordinateProduct_eq_off_support
    (coordinates : List Nat) (F G : Nat → Nat → Nat)
    (support : Nat → Nat → Bool) (i : Nat)
    (hfactor : ∀ p ∈ coordinates, support p i = false → F p i = G p i)
    (hoff : coordinateSupport coordinates support i = false) :
    coordinateProduct coordinates F i = coordinateProduct coordinates G i := by
  induction coordinates with
  | nil => rfl
  | cons p ps ih =>
    simp only [coordinateSupport, Bool.or_eq_false_iff] at hoff
    have hp : F p i = G p i := hfactor p (by simp) hoff.1
    have hps := ih (fun q hq => hfactor q (by simp [hq])) hoff.2
    simp only [coordinateProduct, hp, hps]

private theorem countP_le_of_supported_implication
    (positions : List Nat) (P Q R : Nat → Bool)
    (h : ∀ i ∈ positions, P i = true → Q i = true ∨ R i = true) :
    positions.countP P ≤ positions.countP Q + positions.countP R := by
  have hle : positions.countP P ≤ positions.countP (fun i => Q i || R i) := by
    apply List.countP_mono_left
    intro i hi hpi
    simpa using h i hi hpi
  exact Nat.le_trans hle (countP_or_le positions Q R)

/-- A threshold observable on a finite list of nonnegative integer values.
Positions may repeat; such repetitions represent integer observation weights. -/
def valueThresholdCount (positions : List Nat) (value : Nat → Nat)
    (threshold : Nat) : Nat :=
  positions.countP fun i => decide (threshold ≤ value i)

/-- Raising a shared baseline only on a support can promote at most as many
positions as that support contains. -/
theorem threshold_promotion_bound (positions : List Nat)
    (baseline value : Nat → Nat) (support : Nat → Bool) (threshold : Nat)
    (hraise : ∀ i ∈ positions, baseline i ≤ value i)
    (hoff : ∀ i ∈ positions, support i = false → value i = baseline i) :
    valueThresholdCount positions baseline threshold ≤
        valueThresholdCount positions value threshold ∧
    valueThresholdCount positions value threshold ≤
        valueThresholdCount positions baseline threshold + positions.countP support := by
  constructor
  · apply List.countP_mono_left
    intro i hi hbase
    simp only [decide_eq_true_eq] at hbase ⊢
    exact Nat.le_trans hbase (hraise i hi)
  · apply countP_le_of_supported_implication
    intro i hi hvalue
    cases hs : support i with
    | false =>
      left
      simpa only [hoff i hi hs] using hvalue
    | true => exact Or.inr rfl

/-- Directional displacement for two monotone promotions of a shared baseline
is bounded by the destination support alone. -/
theorem shared_baseline_sensitivity (positions : List Nat)
    (baseline oldValue newValue : Nat → Nat) (oldSupport newSupport : Nat → Bool)
    (threshold : Nat)
    (holdRaise : ∀ i ∈ positions, baseline i ≤ oldValue i)
    (hnewRaise : ∀ i ∈ positions, baseline i ≤ newValue i)
    (holdOff : ∀ i ∈ positions, oldSupport i = false → oldValue i = baseline i)
    (hnewOff : ∀ i ∈ positions, newSupport i = false → newValue i = baseline i) :
    valueThresholdCount positions newValue threshold ≤
        valueThresholdCount positions oldValue threshold + positions.countP newSupport ∧
    valueThresholdCount positions oldValue threshold ≤
        valueThresholdCount positions newValue threshold + positions.countP oldSupport := by
  have hOld := threshold_promotion_bound positions baseline oldValue oldSupport
    threshold holdRaise holdOff
  have hNew := threshold_promotion_bound positions baseline newValue newSupport
    threshold hnewRaise hnewOff
  omega

private theorem coordinateProduct_one_le (coordinates : List Nat)
    (F : Nat → Nat → Nat) (i : Nat)
    (hpositive : ∀ p ∈ coordinates, 1 ≤ F p i) :
    1 ≤ coordinateProduct coordinates F i := by
  induction coordinates with
  | nil => simp [coordinateProduct]
  | cons p ps ih =>
    have hp := hpositive p (by simp)
    have hps := ih (fun q hq => hpositive q (by simp [hq]))
    exact Nat.mul_le_mul hp hps

private theorem coordinateProduct_all_one (coordinates : List Nat) (i : Nat) :
    coordinateProduct coordinates (fun _ _ => 1) i = 1 := by
  induction coordinates with
  | nil => rfl
  | cons p ps ih => simp only [coordinateProduct, ih, Nat.mul_one]

/-- Sharp multicoordinate sensitivity for multiplicative promotion of a common
baseline. Each factor is at least one and equals one outside its own support.
The estimate charges each destination coordinate support only once.
For prime factors, each support will be one divisibility residue class. -/
theorem multiplicative_promotion_sensitivity
    (coordinates positions : List Nat) (baseline : Nat → Nat)
    (oldFactor newFactor : Nat → Nat → Nat)
    (oldSupport newSupport : Nat → Nat → Bool) (threshold : Nat)
    (holdPositive : ∀ p ∈ coordinates, ∀ i ∈ positions, 1 ≤ oldFactor p i)
    (hnewPositive : ∀ p ∈ coordinates, ∀ i ∈ positions, 1 ≤ newFactor p i)
    (holdOff : ∀ p ∈ coordinates, ∀ i ∈ positions,
      oldSupport p i = false → oldFactor p i = 1)
    (hnewOff : ∀ p ∈ coordinates, ∀ i ∈ positions,
      newSupport p i = false → newFactor p i = 1) :
    valueThresholdCount positions
        (fun i => baseline i * coordinateProduct coordinates newFactor i) threshold ≤
      valueThresholdCount positions
        (fun i => baseline i * coordinateProduct coordinates oldFactor i) threshold +
      coordinateBudget coordinates positions newSupport ∧
    valueThresholdCount positions
        (fun i => baseline i * coordinateProduct coordinates oldFactor i) threshold ≤
      valueThresholdCount positions
        (fun i => baseline i * coordinateProduct coordinates newFactor i) threshold +
      coordinateBudget coordinates positions oldSupport := by
  have hOldRaise (i : Nat) (hi : i ∈ positions) :
      baseline i ≤ baseline i * coordinateProduct coordinates oldFactor i := by
    have h := Nat.mul_le_mul_left (baseline i)
      (coordinateProduct_one_le coordinates oldFactor i (fun p hp => holdPositive p hp i hi))
    simpa using h
  have hNewRaise (i : Nat) (hi : i ∈ positions) :
      baseline i ≤ baseline i * coordinateProduct coordinates newFactor i := by
    have h := Nat.mul_le_mul_left (baseline i)
      (coordinateProduct_one_le coordinates newFactor i (fun p hp => hnewPositive p hp i hi))
    simpa using h
  have hOldOff (i : Nat) (hi : i ∈ positions)
      (hs : coordinateSupport coordinates oldSupport i = false) :
      baseline i * coordinateProduct coordinates oldFactor i = baseline i := by
    have h := coordinateProduct_eq_off_support coordinates oldFactor (fun _ _ => 1)
      oldSupport i (fun p hp => holdOff p hp i hi) hs
    rw [h, coordinateProduct_all_one, Nat.mul_one]
  have hNewOff (i : Nat) (hi : i ∈ positions)
      (hs : coordinateSupport coordinates newSupport i = false) :
      baseline i * coordinateProduct coordinates newFactor i = baseline i := by
    have h := coordinateProduct_eq_off_support coordinates newFactor (fun _ _ => 1)
      newSupport i (fun p hp => hnewOff p hp i hi) hs
    rw [h, coordinateProduct_all_one, Nat.mul_one]
  have h := shared_baseline_sensitivity positions baseline
    (fun i => baseline i * coordinateProduct coordinates oldFactor i)
    (fun i => baseline i * coordinateProduct coordinates newFactor i)
    (coordinateSupport coordinates oldSupport) (coordinateSupport coordinates newSupport)
    threshold hOldRaise hNewRaise hOldOff hNewOff
  have hOld := coordinateSupport_count_le_budget coordinates positions oldSupport
  have hNew := coordinateSupport_count_le_budget coordinates positions newSupport
  omega

/-- The destination support can all be promoted: constant one is sharp. -/
example : valueThresholdCount [1,2,3,4] (fun _ => 1) 2 = 0 ∧
    valueThresholdCount [1,2,3,4] (fun i => if 2 ∣ i then 2 else 1) 2 = 2 ∧
    ([1,2,3,4] : List Nat).countP (fun i => decide (2 ∣ i)) = 2 := by decide

/-- Dropping monotonicity breaks the directional support claim: the old
perturbation can suppress an observation even when the new support is empty. -/
example : valueThresholdCount [1] (fun _ => 0) 1 = 0 ∧
    valueThresholdCount [1] (fun _ => 1) 1 = 1 ∧
    ([1] : List Nat).countP (fun _ => false) = 0 := by decide

example : valueThresholdCount [] (fun _ => 7) 3 = 0 ∧
    coordinateBudget [] [1,2,3] (fun _ _ => true) = 0 ∧
    coordinateProduct [] (fun _ _ => 0) 9 = 1 := by decide

#print axioms coordinateSupport_count_le_budget
#print axioms coordinateProduct_eq_off_support
#print axioms threshold_promotion_bound
#print axioms shared_baseline_sensitivity
#print axioms multiplicative_promotion_sensitivity

end Erdos461
