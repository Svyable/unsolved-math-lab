/-
Erdos 460 bridge spine -- Nat-scaled excess / owner-location core.

LABEL: PURE (core Lean only, no Mathlib) once compiled exit 0 with
standard axioms only. This file does NOT prove Erdos 460, does NOT
prove the excess lemma sum_a (H_a - sqrt(log Y)/a)_+ = o(log Y),
and does NOT prove any APR/BV input. It formalizes exactly the
finite, scaled bookkeeping step that any such input must pass
through:

  charges c_i (Nat-scaled H_a), uniform cap T (Nat-scaled
  sqrt(log Y)/a after the a-scaling), n owners.

  (1) total charge  <=  n * T + excess,  excess = sum_i (c_i - T)_+
  (2) hence total > n*T + E  forces  excess > E   (contrapositive
      form of the excess lemma's job)
  (3) owner location: excess > n * B forces some single owner with
      c_i - T > B, i.e. c_i > T + B. Large excess cannot hide
      spread below every per-owner bound; it has an address.
  (4) sharpness: if every c_i >= T then total = n*T + excess
      exactly, so (1) loses nothing in the saturated regime;
      if every c_i <= T then excess = 0.

Clone inherits the plan, never the status: the analytic inputs
(prime mass, Selberg tail, APR obstruction) remain WRITTEN /
CONDITIONAL / OPEN as labelled in BRIDGE.md, not in this file.
-/

namespace Erdos460Bridge

/-- Sum of a list of Nat-scaled charges. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Total excess over cap `T`: `sum_i (c_i - T)_+`, Nat subtraction
    is exactly the positive part. -/
def excessList (T : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x - T) + excessList T xs

/-- Per-charge decomposition: `c <= T + (c - T)_+`. -/
theorem charge_le_cap_add_excess (T c : Nat) : c ≤ T + (c - T) := by
  omega

/-- (1) Excess decomposition: total charge is at most cap mass
    plus excess. This is the scaled skeleton of
    `sum_a H_a <= sum_a sqrt(log Y)/a + sum_a (H_a - sqrt(log Y)/a)_+`
    in the uniform-cap normalization. -/
theorem total_le_cap_add_excess (T : Nat) (xs : List Nat) :
    sumList xs ≤ xs.length * T + excessList T xs := by
  induction xs with
  | nil => simp [sumList, excessList]
  | cons x xs ih =>
      simp only [sumList, excessList, List.length_cons]
      have hexp : (xs.length + 1) * T = xs.length * T + T := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- (2) Forcing form: if the total beats cap mass by more than `E`,
    the excess itself exceeds `E`. Equivalently, an excess bound
    `excess <= E` caps the total at `n * T + E`; no other hiding
    place exists. -/
theorem excess_gt_of_total_gt (T E : Nat) (xs : List Nat)
    (h : xs.length * T + E < sumList xs) :
    E < excessList T xs := by
  have h1 := total_le_cap_add_excess T xs
  omega

/-- Contrapositive cap form of (2), stated for direct consumption
    by an excess-lemma input. -/
theorem total_le_of_excess_le (T E : Nat) (xs : List Nat)
    (h : excessList T xs ≤ E) :
    sumList xs ≤ xs.length * T + E := by
  have h1 := total_le_cap_add_excess T xs
  omega

/-- Average-to-owner pigeonhole for plain sums: if a sum beats
    `n * B`, some single entry beats `B`. -/
theorem exists_gt_of_sum_gt (B : Nat) :
    ∀ xs : List Nat, xs.length * B < sumList xs →
      ∃ x ∈ xs, B < x := by
  intro xs
  induction xs with
  | nil =>
      intro h
      simp [sumList] at h
  | cons x xs ih =>
      intro h
      simp only [sumList, List.length_cons] at h
      by_cases hx : B < x
      · exact ⟨x, by simp, hx⟩
      · have htail : xs.length * B < sumList xs := by
          -- (xs.length + 1) * B = xs.length * B + B and x <= B
          have hexp : (xs.length + 1) * B = xs.length * B + B := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨y, hy_mem, hy_gt⟩ := ih htail
        exact ⟨y, by simp [hy_mem], hy_gt⟩

/-- Excess list is the sum of the per-owner positive parts. -/
theorem excessList_eq_sumList_map (T : Nat) (xs : List Nat) :
    excessList T xs = sumList (xs.map (fun x => x - T)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [excessList, sumList, ih]

/-- (3) Owner location: excess beating `n * B` has an address --
    some single owner carries per-owner excess `> B`, i.e. charge
    `> T + B`. This is the finite step an APR-type input must
    contradict (owners in the forbidden configuration cannot
    carry that charge), or else that owner is where the mass is. -/
theorem exists_owner_excess_gt (T B : Nat) (xs : List Nat)
    (h : xs.length * B < excessList T xs) :
    ∃ x ∈ xs, B < x - T ∧ T + B < x := by
  rw [excessList_eq_sumList_map] at h
  have hlen : (xs.map (fun x => x - T)).length = xs.length :=
    List.length_map (fun x => x - T)
  rw [← hlen] at h
  obtain ⟨y, hy_mem, hy_gt⟩ := exists_gt_of_sum_gt B _ h
  obtain ⟨x, hx_mem, hx_eq⟩ := List.mem_map.mp hy_mem
  exact ⟨x, hx_mem, by omega, by omega⟩

/-- (3') Delay dichotomy, usable form: either every owner is within
    `B` of cap (excess is spread thin, total `<= n * (T + B)`),
    or some owner exceeds `T + B` (excess has a located carrier).
    No third regime. -/
theorem owner_dichotomy (T B : Nat) (xs : List Nat) :
    (∀ x ∈ xs, x ≤ T + B) ∨ (∃ x ∈ xs, T + B < x) := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
      by_cases hx : x ≤ T + B
      · cases ih with
        | inl hall =>
            refine Or.inl ?_
            intro y hy
            simp only [List.mem_cons] at hy
            cases hy with
            | inl h => omega
            | inr h => exact hall y h
        | inr hex =>
            obtain ⟨y, hy_mem, hy_gt⟩ := hex
            exact Or.inr ⟨y, by simp [hy_mem], hy_gt⟩
      · exact Or.inr ⟨x, by simp, by omega⟩

/-- Bounded owners bound excess: if every charge is `<= T + B`
    then excess `<= n * B`. -/
theorem excess_le_of_forall_le (T B : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ T + B) →
      excessList T xs ≤ xs.length * B := by
  intro xs
  induction xs with
  | nil => intro _; simp [excessList]
  | cons x xs ih =>
      intro hall
      have hx : x ≤ T + B := hall x (by simp)
      have htail : excessList T xs ≤ xs.length * B :=
        ih (fun y hy => hall y (by simp [hy]))
      simp only [excessList, List.length_cons]
      have hexp : (xs.length + 1) * B = xs.length * B + B := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- (4a) Sharpness in the saturated regime: if every charge is at
    least cap, decomposition (1) is an equality. -/
theorem total_eq_cap_add_excess_of_forall_ge (T : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, T ≤ x) →
      sumList xs = xs.length * T + excessList T xs := by
  intro xs
  induction xs with
  | nil => intro _; simp [sumList, excessList]
  | cons x xs ih =>
      intro hall
      have hx : T ≤ x := hall x (by simp)
      have htail := ih (fun y hy => hall y (by simp [hy]))
      simp only [sumList, excessList, List.length_cons]
      have hexp : (xs.length + 1) * T = xs.length * T + T := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- (4b) Boundary: charges at or below cap contribute zero excess. -/
theorem excess_eq_zero_of_forall_le (T : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ T) → excessList T xs = 0 := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro hall
      have hx : x ≤ T := hall x (by simp)
      have htail := ih (fun y hy => hall y (by simp [hy]))
      simp [excessList, htail]
      omega

/-- Combined bridge corollary: total beating `n * T + n * B`
    forces a located owner above `T + B`. (Total mass in excess
    of cap-plus-uniform-slack cannot be ownerless.) -/
theorem exists_owner_gt_of_total_gt (T B : Nat) (xs : List Nat)
    (h : xs.length * T + xs.length * B < sumList xs) :
    ∃ x ∈ xs, T + B < x := by
  have hexcess : xs.length * B < excessList T xs :=
    excess_gt_of_total_gt T (xs.length * B) xs h
  obtain ⟨x, hx_mem, _, hx_gt⟩ := exists_owner_excess_gt T B xs hexcess
  exact ⟨x, hx_mem, hx_gt⟩

/- Concrete non-vacuity witnesses (boundary + falsifier shape):
   cap 10, charges [10, 25, 3]: total 38, cap mass 30, excess 15,
   owner 25 located above 10 + 2 since total 38 > 30 + 3 * 2
   (and excess 15 > 3 * 4, so excess alone locates it above 14). -/
example : sumList [10, 25, 3] = 38 := rfl
example : excessList 10 [10, 25, 3] = 15 := rfl
example : excessList 10 [10, 10, 10] = 0 := rfl
example : ∃ x ∈ [10, 25, 3], 10 + 2 < x :=
  exists_owner_gt_of_total_gt 10 2 [10, 25, 3] (by decide)
example : ∃ x ∈ [10, 25, 3], 4 < x - 10 ∧ 10 + 4 < x :=
  exists_owner_excess_gt 10 4 [10, 25, 3] (by decide)

end Erdos460Bridge

#print axioms Erdos460Bridge.total_le_cap_add_excess
#print axioms Erdos460Bridge.excess_gt_of_total_gt
#print axioms Erdos460Bridge.exists_owner_excess_gt
#print axioms Erdos460Bridge.owner_dichotomy
#print axioms Erdos460Bridge.total_eq_cap_add_excess_of_forall_ge
#print axioms Erdos460Bridge.exists_owner_gt_of_total_gt
