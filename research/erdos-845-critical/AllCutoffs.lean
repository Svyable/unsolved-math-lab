import FiniteCount

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical

/-- The common upper endpoint of the certified finite witness. -/
def witnessCap (p T : Nat) : Nat :=
  2*p*T*(columnCount p T+1)

theorem witnessCap_mono (p T U : Nat) (h : T ≤ U) :
    witnessCap p T ≤ witnessCap p U := by
  have h1 := Nat.mul_le_mul_left (2*p) h
  have h2 := columnCount_mono p T U h
  have h3 : columnCount p T+1 ≤ columnCount p U+1 := by omega
  exact Nat.le_trans
    (Nat.mul_le_mul_right (columnCount p T+1) h1)
    (Nat.mul_le_mul_left (2*p*U) h3)

theorem witnessCap_strict_step (p T : Nat) (hp : 0 < p) :
    witnessCap p T < witnessCap p (T+1) := by
  have ha : 0 < 2*p := Nat.mul_pos (by decide) hp
  have h1 : 2*p*T < 2*p*(T+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) ha
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < columnCount p T+1 by omega)
  have hc := columnCount_mono p T (T+1) (by omega)
  have h3 := Nat.mul_le_mul_left (2*p*(T+1))
    (show columnCount p T+1 ≤ columnCount p (T+1)+1 by omega)
  exact Nat.lt_of_lt_of_le h2 h3

theorem witnessCap_ge_scale (p T : Nat) (hp : 0 < p) :
    T ≤ witnessCap p T := by
  have hA : 1 ≤ 2*p := by omega
  have hB : 1 ≤ columnCount p T+1 := by omega
  calc
    T ≤ 2*p*T := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right T hA
    _ ≤ witnessCap p T := by
      unfold witnessCap
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*p*T) hB

/-- A scale can always be chosen below an arbitrary cutoff, with the next scale above it. -/
theorem cutoff_scale (p X : Nat) (hp : 0 < p) (hX : witnessCap p 1 ≤ X) :
    ∃ T : Nat, 0 < T ∧ witnessCap p T ≤ X ∧ X < witnessCap p (T+1) := by
  induction X with
  | zero =>
    have h := witnessCap_ge_scale p 1 hp
    omega
  | succ X ih =>
    by_cases hprev : witnessCap p 1 ≤ X
    · obtain ⟨T, ht, hlo, hhi⟩ := ih hprev
      by_cases hnext : witnessCap p (T+1) ≤ X+1
      · have he : witnessCap p (T+1) = X+1 := by omega
        have hs := witnessCap_strict_step p (T+1) hp
        exact ⟨T+1, by omega, hnext, by omega⟩
      · exact ⟨T, ht, by omega, by omega⟩
    · have he : witnessCap p 1 = X+1 := by omega
      have hs := witnessCap_strict_step p 1 hp
      exact ⟨1, by decide, hX, by omega⟩

/-- Elementary square scale; no analytic logarithm or square root is needed. -/
theorem square_scale (K : Nat) (hK : 0 < K) :
    ∃ q : Nat, 1 ≤ q ∧ K ≤ q*q ∧ q*q ≤ 4*K := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hk : K = 0
    · subst K
      exact ⟨1, by decide, by decide, by decide⟩
    · obtain ⟨q, hq, hlo, hhi⟩ := ih (by omega)
      by_cases h : K+1 ≤ q*q
      · exact ⟨q, hq, h, by omega⟩
      · have he : q*q = K := by omega
        have hqle : q ≤ q*q := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hq
        refine ⟨q+1, by omega, ?_, ?_⟩ <;>
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] <;> omega

theorem witnessCap_double_bound (p T : Nat) (hp : 1 < p)
    (ho : p % 2 = 1) (hT : 0 < T) :
    witnessCap p (2*T) ≤ 8*p*(T*columnCount p T) := by
  have hk := columnCount_ge_two p T hp ho hT
  have hd := columnCount_double p T (by omega) hT
  have hcount : columnCount p T+1+1 ≤ 2*columnCount p T := by omega
  unfold witnessCap
  rw [hd]
  calc
    2*p*(2*T)*(columnCount p T+1+1) =
        4*p*T*(columnCount p T+1+1) := by
          calc
            _ = (2*2)*p*T*(columnCount p T+1+1) := by ac_rfl
            _ = _ := rfl
    _ ≤ 4*p*T*(2*columnCount p T) := Nat.mul_le_mul_left _ hcount
    _ = 8*p*(T*columnCount p T) := by
      calc
        _ = (4*2)*p*(T*columnCount p T) := by ac_rfl
        _ = _ := rfl

/-- Every cutoff beyond the first cap has a concrete finite lower-bound witness.
The integer scale is quantified, not an unproved asymptotic hypothesis. -/
theorem critical_density_all_cutoffs (p X : Nat) (hp : 1 < p)
    (ho : p % 2 = 1) (hX : witnessCap p 1 ≤ X) :
    ∃ q : Nat, ∃ values : List Int,
      1 ≤ q ∧ q*q ≤ 4*(columnCount p X+1) ∧
      values.Nodup ∧
      (∀ n ∈ values, 0 < n ∧ n ≤ (X : Int) ∧ ShortRepresentation p n) ∧
      X ≤ 256*p*q*values.length := by
  obtain ⟨T, hT, hlo, hhi⟩ := cutoff_scale p X (by omega) hX
  have hTX := Nat.le_trans (witnessCap_ge_scale p T (by omega)) hlo
  have hk := columnCount_mono p T X hTX
  obtain ⟨q, hq, hs, hsq⟩ := square_scale (columnCount p X+1) (by omega)
  have hsT : columnCount p T+1 ≤ q*q := by omega
  obtain ⟨values, hnd, hval, hcount⟩ :=
    critical_density_finite p T q hp ho hT hq hsT
  have hnext := witnessCap_mono p (T+1) (2*T) (by omega)
  have hdouble := witnessCap_double_bound p T hp ho hT
  have hscaled := Nat.mul_le_mul_left (8*p) hcount
  have he : 8*p*(32*q*values.length) = 256*p*q*values.length := by
    calc
      _ = (8*32)*p*q*values.length := by ac_rfl
      _ = _ := rfl
  rw [he] at hscaled
  refine ⟨q, values, hq, hsq, hnd, ?_, by omega⟩
  intro n hn
  obtain ⟨hnpos, hncap, hrep⟩ := hval n hn
  have hcap : witnessCap p T = 2*p*T*(columnCount p T+1) := rfl
  rw [hcap] at hlo
  exact ⟨hnpos, by omega, hrep⟩

theorem cutoff_fixture : witnessCap 3 1 = 18 ∧ witnessCap 3 2 = 48 := by decide

#print axioms witnessCap_mono
#print axioms witnessCap_strict_step
#print axioms witnessCap_ge_scale
#print axioms cutoff_scale
#print axioms square_scale
#print axioms witnessCap_double_bound
#print axioms critical_density_all_cutoffs
#print axioms cutoff_fixture

end Erdos845Critical
