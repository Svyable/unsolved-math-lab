import WindowCore

namespace Erdos461

/-- Keep the last occurrence of each value. -/
def distinctValues : List Nat → List Nat
  | [] => []
  | a :: xs => if a ∈ xs then distinctValues xs else a :: distinctValues xs

/-- The number of distinct values in a finite list. -/
def distinctCount (xs : List Nat) : Nat := (distinctValues xs).length

@[simp] theorem mem_distinctValues (a : Nat) (xs : List Nat) :
    a ∈ distinctValues xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [distinctValues]
  | cons b xs ih =>
    by_cases hb : b ∈ xs
    · simp only [distinctValues, ite_eq_left hb, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro h
        rcases h with h | h
        · simpa [h] using hb
        · exact h
    · simp [distinctValues, hb, ih]

theorem nodup_distinctValues (xs : List Nat) : (distinctValues xs).Nodup := by
  induction xs with
  | nil => simp [distinctValues]
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simpa [distinctValues, ha] using ih
    · simp [distinctValues, ha, List.nodup_cons, ih]

@[simp] theorem distinctCount_nil : distinctCount [] = 0 := rfl

theorem distinctCount_cons (a : Nat) (xs : List Nat) :
    distinctCount (a :: xs) = distinctCount xs + if a ∈ xs then 0 else 1 := by
  by_cases h : a ∈ xs <;> simp [distinctCount, distinctValues, h]

/-- Count every large position, but only distinct small values. -/
def occupancy (t : Nat) (xs : List Nat) : Nat :=
  (xs.filter (fun a => decide (t ≤ a))).length +
    distinctCount (xs.filter (fun a => decide (a < t)))

/-- Large values can be counted as positions when they do not repeat. -/
theorem distinctCount_eq_occupancy (t : Nat) (xs : List Nat)
    (h : (xs.filter (fun a => decide (t ≤ a))).Nodup) :
    distinctCount xs = occupancy t xs := by
  revert h
  induction xs with
  | nil => intro h; rfl
  | cons a xs ih =>
    intro h
    by_cases ha : t ≤ a
    · have hparts : a ∉ xs ∧ (xs.filter (fun a => decide (t ≤ a))).Nodup := by
        simpa [List.filter_cons, ha, List.nodup_cons] using h
      have hi := ih hparts.2
      have hsmall : ¬a < t := by omega
      simp only [distinctCount_cons, ite_eq_right hparts.1, occupancy, List.filter_cons,
        decide_eq_true_eq, ha, ite_true, hsmall, ite_false, List.length_cons]
      unfold occupancy at hi
      omega
    · have hsmall : a < t := by omega
      have htail : (xs.filter (fun a => decide (t ≤ a))).Nodup := by
        simpa [List.filter_cons, ha] using h
      have hi := ih htail
      have hmem : (a ∈ xs.filter (fun a => decide (a < t))) ↔ a ∈ xs := by
        simp [hsmall]
      simp only [distinctCount_cons, occupancy, List.filter_cons, decide_eq_true_eq,
        ha, ite_false, hsmall, ite_true, hmem]
      unfold occupancy at hi
      omega

theorem small_filter_map_eq (t : Nat) (indices : List Nat) (s c : Nat → Nat)
    (hsmall : ∀ i ∈ indices, s i < t → c i = s i)
    (hlarge : ∀ i ∈ indices, t ≤ c i ↔ t ≤ s i) :
    (indices.map s).filter (fun a => decide (a < t)) =
      (indices.map c).filter (fun a => decide (a < t)) := by
  revert hsmall hlarge
  induction indices with
  | nil => intros; rfl
  | cons i is ih =>
    intro hsmall hlarge
    have hs := hsmall i (by simp)
    have hl := hlarge i (by simp)
    have he := ih (by intro j hj; exact hsmall j (by simp [hj]))
      (by intro j hj; exact hlarge j (by simp [hj]))
    by_cases hi : s i < t
    · simp [List.map_cons, hs hi, hi, he]
    · have hc : ¬c i < t := by omega
      simp [List.map_cons, hi, hc, he]

theorem large_filter_map_length_eq (t : Nat) (indices : List Nat) (s c : Nat → Nat)
    (hlarge : ∀ i ∈ indices, t ≤ c i ↔ t ≤ s i) :
    ((indices.map s).filter (fun a => decide (t ≤ a))).length =
      ((indices.map c).filter (fun a => decide (t ≤ a))).length := by
  revert hlarge
  induction indices with
  | nil => intros; rfl
  | cons i is ih =>
    intro hlarge
    have hl := hlarge i (by simp)
    have he := ih (by intro j hj; exact hlarge j (by simp [hj]))
    by_cases hi : t ≤ s i
    · have hc : t ≤ c i := hl.mpr hi
      simp [List.map_cons, hi, hc, he]
    · have hc : ¬t ≤ c i := by omega
      simp [List.map_cons, hi, hc, he]

/-- A cap preserves occupancy if it preserves small values and the threshold
decision. It may collapse distinct large values, still counted as positions. -/
theorem occupancy_map_invariant (t : Nat) (indices : List Nat) (s c : Nat → Nat)
    (hsmall : ∀ i ∈ indices, s i < t → c i = s i)
    (hlarge : ∀ i ∈ indices, t ≤ c i ↔ t ≤ s i) :
    occupancy t (indices.map s) = occupancy t (indices.map c) := by
  unfold occupancy
  rw [small_filter_map_eq t indices s c hsmall hlarge,
    large_filter_map_length_eq t indices s c hlarge]

/-- Injectivity is needed only for values passing the threshold. -/
theorem large_filter_nodup_of_injective (t : Nat) (indices : List Nat)
    (s : Nat → Nat) (hindices : indices.Nodup)
    (hinj : ∀ i ∈ indices, ∀ j ∈ indices, t ≤ s i → s i = s j → i = j) :
    ((indices.map s).filter (fun a => decide (t ≤ a))).Nodup := by
  revert hindices hinj
  induction indices with
  | nil => intros; simp
  | cons i is ih =>
    intro hindices hinj
    have hparts := List.nodup_cons.mp hindices
    have htail := ih hparts.2 (by
      intro j hj k hk ht he
      exact hinj j (by simp [hj]) k (by simp [hk]) ht he)
    by_cases hi : t ≤ s i
    · have hnot : s i ∉ (is.map s).filter (fun a => decide (t ≤ a)) := by
        intro hm
        have hmap := (List.mem_filter.mp hm).1
        obtain ⟨j, hj, he⟩ := List.mem_map.mp hmap
        have hij := hinj i (by simp) j (by simp [hj]) hi he.symm
        exact hparts.1 (by simpa [hij] using hj)
      simpa [List.map_cons, List.filter_cons, hi, List.nodup_cons] using
        And.intro hnot htail
    · simpa [List.map_cons, List.filter_cons, hi] using htail

/-- Component values on the positive length-t window. -/
def windowValues (n t : Nat) (s : Nat → Nat) : List Nat :=
  (List.range' 1 t).map (fun i => s (n + i))

/-- Divisibility prevents a large component from repeating in the window. -/
theorem window_large_nodup (n t : Nat) (s : Nat → Nat)
    (hdiv : ∀ m, 0 < m → s m ∣ m) :
    ((windowValues n t s).filter (fun a => decide (t ≤ a))).Nodup := by
  apply large_filter_nodup_of_injective t (List.range' 1 t) (fun i => s (n + i))
    (List.nodup_range')
  intro i hi j hj ht he
  have hi' : 1 ≤ i ∧ i ≤ t := by
    have := List.mem_range'_1.mp hi
    omega
  have hj' : 1 ≤ j ∧ j ≤ t := by
    have := List.mem_range'_1.mp hj
    omega
  have hdi : s (n + i) ∣ n + i := hdiv (n + i) (by omega)
  have hdj : s (n + i) ∣ n + j := by
    rw [he]
    exact hdiv (n + j) (by omega)
  by_cases hij : i ≤ j
  · exact large_common_divisor_forces_equal n t i j (s (n + i)) hi'.1 hij hj'.2 ht hdi hdj
  · exact (large_common_divisor_forces_equal n t j i (s (n + i)) hj'.1
      (by omega) hi'.2 ht hdj hdi).symm

/-- Exact finite occupancy formula for every divisor-valued component map. -/
theorem window_distinctCount_eq_occupancy (n t : Nat) (s : Nat → Nat)
    (hdiv : ∀ m, 0 < m → s m ∣ m) :
    distinctCount (windowValues n t s) = occupancy t (windowValues n t s) :=
  distinctCount_eq_occupancy t _ (window_large_nodup n t s hdiv)

/-- Capped occupancy computes the exact distinct count. -/
theorem window_distinctCount_eq_capped_occupancy (n t : Nat) (s c : Nat → Nat)
    (hdiv : ∀ m, 0 < m → s m ∣ m)
    (hsmall : ∀ m, 0 < m → s m < t → c m = s m)
    (hlarge : ∀ m, 0 < m → (t ≤ c m ↔ t ≤ s m)) :
    distinctCount (windowValues n t s) = occupancy t (windowValues n t c) := by
  rw [window_distinctCount_eq_occupancy n t s hdiv]
  apply occupancy_map_invariant
  · intro i hi
    have hi' := List.mem_range'_1.mp hi
    exact hsmall (n + i) (by omega)
  · intro i hi
    have hi' := List.mem_range'_1.mp hi
    exact hlarge (n + i) (by omega)

/-- Exact periodicity transfers from the finite cap to the original distinct
count, even though the original component values need not themselves be periodic. -/
theorem window_distinctCount_periodic_of_cap (n t Q : Nat) (s c : Nat → Nat)
    (hdiv : ∀ m, 0 < m → s m ∣ m)
    (hsmall : ∀ m, 0 < m → s m < t → c m = s m)
    (hlarge : ∀ m, 0 < m → (t ≤ c m ↔ t ≤ s m))
    (hperiod : ∀ m, c (m + Q) = c m) :
    distinctCount (windowValues (n + Q) t s) = distinctCount (windowValues n t s) := by
  rw [window_distinctCount_eq_capped_occupancy (n + Q) t s c hdiv hsmall hlarge,
    window_distinctCount_eq_capped_occupancy n t s c hdiv hsmall hlarge]
  have hw : windowValues (n + Q) t c = windowValues n t c := by
    unfold windowValues
    apply List.map_congr_left
    intro i _
    rw [show n + Q + i = (n + i) + Q by omega, hperiod]
  rw [hw]

example : distinctCount [1, 1, 4, 8] = 3 := by decide
example : occupancy 4 [1, 1, 4, 4] = 3 := by decide
example : distinctCount [1, 1, 4, 4] = 2 := by decide

#print axioms distinctCount_eq_occupancy
#print axioms occupancy_map_invariant
#print axioms window_large_nodup
#print axioms window_distinctCount_eq_capped_occupancy
#print axioms window_distinctCount_periodic_of_cap

end Erdos461
