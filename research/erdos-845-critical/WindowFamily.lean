import Window
import WindowInjection
import Concentration
import ChoiceEnumeration

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical

/-- The consecutive active dyadic columns, viewed as ordinary integer summands. -/
def actualWeights (p t : Nat) : Nat → Nat → List Int
  | _, 0 => []
  | a, k+1 => (windowWeight p t a : Int) :: actualWeights p t (a+1) k

theorem actualWeights_length (p t a k : Nat) :
    (actualWeights p t a k).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [actualWeights, List.length_cons, ih]

theorem actualWeights_mem (p t a k : Nat) (w : Int)
    (hw : w ∈ actualWeights p t a k) :
    ∃ i, i < k ∧ w = (windowWeight p t (a+i) : Int) := by
  induction k generalizing a with
  | zero => simp [actualWeights] at hw
  | succ k ih =>
    simp only [actualWeights, List.mem_cons] at hw
    cases hw with
    | inl hw =>
      exact ⟨0, by omega, by simpa using hw⟩
    | inr hw =>
      obtain ⟨i, hi, he⟩ := ih (a+1) hw
      refine ⟨i+1, by omega, ?_⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using he

theorem actualWeights_nodup (p t a k : Nat) (ho : p % 2 = 1) :
    (actualWeights p t a k).Nodup := by
  induction k generalizing a with
  | zero => simp [actualWeights]
  | succ k ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨i, hi, he⟩ := actualWeights_mem p t (a+1) k
        (windowWeight p t a : Int) hm
      have hn : windowWeight p t a = windowWeight p t ((a+1)+i) := by omega
      have hx := windowWeight_injective p t ho hn
      omega
    · exact ih (a+1)

theorem total_actualWeights_prefix (p t a k : Nat) :
    total (actualWeights p t a k) + (windowSum p t a : Int) =
      (windowSum p t (a+k) : Int) := by
  induction k generalizing a with
  | zero => simp [actualWeights]
  | succ k ih =>
    have hh := ih (a+1)
    have hs : (windowSum p t (a+1) : Int) =
        (windowWeight p t a : Int) + (windowSum p t a : Int) := by
      simp only [windowSum, Int.natCast_add]
    rw [hs] at hh
    have he : (a+1)+k = a+(k+1) := by omega
    rw [he] at hh
    simp only [actualWeights, total_cons]
    omega

theorem total_actualWeights (p t k : Nat) :
    total (actualWeights p t 0 k) = (windowSum p t k : Int) := by
  simpa [windowSum] using total_actualWeights_prefix p t 0 k

theorem total_full_actualWeights (p t : Nat) :
    total (actualWeights p t 0 (columnCount p t)) = (actualWindowSum p t : Int) := by
  exact total_actualWeights p t (columnCount p t)

theorem actualWeights_bounds (p t a k : Nat) (hp : 1 < p)
    (ha : ∀ i, i < k → 2^(a+i) < p*t) :
    ∀ w ∈ actualWeights p t a k, (t : Int) ≤ w ∧ w < (p*t : Nat) := by
  intro w hw
  obtain ⟨i, hi, he⟩ := actualWeights_mem p t a k w hw
  have hh := windowWeight_mem p t (a+i) hp (ha i hi)
  omega

theorem full_actualWeights_bounds (p t : Nat) (hp : 1 < p) :
    ∀ w ∈ actualWeights p t 0 (columnCount p t),
      (t : Int) ≤ w ∧ w < (p*t : Nat) := by
  apply actualWeights_bounds p t 0 (columnCount p t) hp
  intro i hi
  simpa only [Nat.zero_add] using columnCount_minimal p t i hi

theorem full_actualWeights_positive (p t : Nat) (hp : 1 < p) (ht : 0 < t) :
    ∀ w ∈ actualWeights p t 0 (columnCount p t), 0 < w := by
  intro w hw
  have hh := full_actualWeights_bounds p t hp w hw
  omega

theorem full_actualWeights_dyadic_bound (p t T : Nat) (hp : 1 < p)
    (ht : t ≤ 2*T) :
    ∀ w ∈ actualWeights p t 0 (columnCount p t),
      0 ≤ w ∧ w ≤ (2*p*T : Nat) := by
  intro w hw
  have hh := full_actualWeights_bounds p t hp w hw
  have hm := Nat.mul_le_mul_left p ht
  have he : p*(2*T) = 2*p*T := by grind
  rw [he] at hm
  omega

theorem actualWeights_smooth (p t a k : Nat) :
    ∀ w ∈ actualWeights p t a k,
      ∃ r b : Nat, w = (2^r*p^b : Nat) := by
  intro w hw
  obtain ⟨i, hi, he⟩ := actualWeights_mem p t a k w hw
  exact ⟨a+i, coverExponent p t (a+i), he⟩

theorem chooseSum_actualWeights (p t a k : Nat) (bs : List Bool)
    (hl : bs.length = k) :
    chooseSum (actualWeights p t a k) bs = actualChoiceSum p t a bs := by
  induction bs generalizing a k with
  | nil =>
    have hk : k = 0 := by simpa using hl.symm
    subst k
    rfl
  | cons b bs ih =>
    cases k with
    | zero => simp at hl
    | succ k =>
      have hb : bs.length = k := by simpa using hl
      simp only [actualWeights, chooseSum, actualChoiceSum]
      rw [ih (a+1) k hb]

theorem subsetSums_actualWeights_nodup (p t k : Nat) (ho : p % 2 = 1) :
    (subsetSums (actualWeights p t 0 k)).Nodup := by
  apply subsetSums_nodup_of_choice_injective
  intro xs ys hx hy he
  have hxl : xs.length = k := by simpa only [actualWeights_length] using hx
  have hyl : ys.length = k := by simpa only [actualWeights_length] using hy
  rw [chooseSum_actualWeights p t 0 k xs hxl,
    chooseSum_actualWeights p t 0 k ys hyl] at he
  exact actualChoiceSum_injective p t k ho xs ys hxl hyl he

/-- A finite sum of distinct positive 2,p-smooth integers lying in one strict
multiplicative p-window. The witness is an ordinary list of its summands. -/
def ShortRepresentation (p : Nat) (n : Int) : Prop :=
  ∃ terms : List Int,
    terms ≠ [] ∧
    terms.Nodup ∧
    (∀ w ∈ terms, ∃ r b : Nat, w = (2^r*p^b : Nat)) ∧
    (∀ u ∈ terms, ∀ v ∈ terms, u < (p : Int)*v) ∧
    total terms = n

theorem full_actualWeights_ratio (p t : Nat) (hp : 1 < p) :
    ∀ u ∈ actualWeights p t 0 (columnCount p t),
      ∀ v ∈ actualWeights p t 0 (columnCount p t), u < (p : Int)*v := by
  intro u hu v hv
  have hbu := full_actualWeights_bounds p t hp u hu
  have hbv := full_actualWeights_bounds p t hp v hv
  have hm := Int.mul_le_mul_of_nonneg_left hbv.1 (Int.natCast_nonneg p)
  have he : ((p*t : Nat) : Int) = (p : Int)*(t : Int) := by
    exact Int.natCast_mul p t
  omega

theorem subsetSum_shortRepresentation (p t : Nat) (hp : 1 < p)
    (ho : p % 2 = 1) (n : Int) (hn : 0 < n)
    (hm : n ∈ subsetSums (actualWeights p t 0 (columnCount p t))) :
    ShortRepresentation p n := by
  obtain ⟨terms, hsub, he⟩ := mem_subsetSums hm
  refine ⟨terms, ?_, hsub.nodup (actualWeights_nodup p t 0 (columnCount p t) ho),
    ?_, ?_, he⟩
  · intro ht
    subst terms
    simp only [total_nil] at he
    omega
  · intro w hw
    exact actualWeights_smooth p t 0 (columnCount p t) w (hsub.subset hw)
  · intro u hu v hv
    exact full_actualWeights_ratio p t hp u (hsub.subset hu) v (hsub.subset hv)

/-- Every subset sum of nonnegative weights is at most their total. -/
theorem subsetSums_le_total (ws : List Int)
    (hpos : ∀ w ∈ ws, 0 ≤ w) :
    ∀ n ∈ subsetSums ws, n ≤ total ws := by
  induction ws with
  | nil => simp [subsetSums]
  | cons w ws ih =>
    have hw := hpos w (by simp)
    have htail : ∀ x ∈ ws, 0 ≤ x := by
      intro x hx
      exact hpos x (by simp [hx])
    intro n hm
    simp only [subsetSums, List.mem_append, List.mem_map] at hm
    simp only [total_cons]
    cases hm with
    | inl hm =>
      have hh := ih htail n hm
      omega
    | inr hm =>
      obtain ⟨x, hx, rfl⟩ := hm
      have hh := ih htail x hx
      omega

theorem actualWindowSum_dyadic_upper (p t T K : Nat) (hp : 1 < p)
    (ht : t ≤ 2*T) (hk : columnCount p t ≤ K) :
    actualWindowSum p t ≤ 2*p*T*K := by
  have hsum := windowSum_upper p t (columnCount p t) hp
    (fun i hi => columnCount_minimal p t i hi)
  have hm1 := Nat.mul_le_mul_right (p*t) hk
  have hm2 := Nat.mul_le_mul_left K (Nat.mul_le_mul_left p ht)
  have he : K*(p*(2*T)) = 2*p*T*K := by grind
  rw [he] at hm2
  unfold actualWindowSum
  omega

theorem subsetSum_actualWindow_upper (p t T K : Nat) (hp : 1 < p)
    (ht : t ≤ 2*T) (hk : columnCount p t ≤ K) (n : Int)
    (hm : n ∈ subsetSums (actualWeights p t 0 (columnCount p t))) :
    n ≤ (2*p*T*K : Nat) := by
  have hn : ∀ w ∈ actualWeights p t 0 (columnCount p t), 0 ≤ w := by
    intro w hw
    have hh := full_actualWeights_bounds p t hp w hw
    omega
  have hh := subsetSums_le_total _ hn n hm
  rw [total_full_actualWeights] at hh
  have hu := actualWindowSum_dyadic_upper p t T K hp ht hk
  omega

theorem columnCount_ge_two (p t : Nat) (hp : 1 < p)
    (ho : p % 2 = 1) (ht : 0 < t) : 2 ≤ columnCount p t := by
  have hp3 : 3 ≤ p := by omega
  have hm := Nat.mul_le_mul_left p (show 1 ≤ t by omega)
  have hc := columnCount_covers p t
  by_cases h : 2 ≤ columnCount p t
  · exact h
  have hk : columnCount p t = 0 ∨ columnCount p t = 1 := by omega
  cases hk with
  | inl hk => simp only [hk, Nat.pow_zero] at hc; omega
  | inr hk => simp only [hk, Nat.pow_one] at hc; omega

theorem actualWeights_fixture :
    actualWeights 3 5 0 4 = [9,6,12,8] ∧
      total (actualWeights 3 5 0 4) = 35 := by decide

#print axioms actualWeights_nodup
#print axioms total_full_actualWeights
#print axioms full_actualWeights_bounds
#print axioms full_actualWeights_dyadic_bound
#print axioms chooseSum_actualWeights
#print axioms subsetSums_actualWeights_nodup
#print axioms subsetSum_shortRepresentation
#print axioms subsetSums_le_total
#print axioms subsetSum_actualWindow_upper
#print axioms columnCount_ge_two
#print axioms actualWeights_fixture

end Erdos845Critical
