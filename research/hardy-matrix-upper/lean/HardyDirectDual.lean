import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace HardyDirectDual

/-- A direct dual certificate for arbitrary nonnegative probes; no mass constraint
on the probes is needed. The trial vector may have either sign. -/
theorem dual_probe {ι : Type*} [Fintype ι]
    (a b z : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, 0 ≤ z i) :
    (∑ i, a i * Real.sqrt (b i))^4 ≤
      (1 + 2 * ∑ i, z i^2) * (∑ i, b i / (1 + 2*z i))^2 *
        ((∑ i, a i^2)^2 + 2 * ∑ i, a i^4) := by
  let A := ∑ i, a i^2
  let U := ∑ i, z i^2
  let V := ∑ i, (a i^2)^2
  let R := ∑ i, z i * a i^2
  let C := ∑ i, b i / (1+2*z i)
  let N := ∑ i, a i * Real.sqrt (b i)
  have hC : 0 ≤ C :=
    Finset.sum_nonneg (fun i _ ↦ div_nonneg (hb i) (by have := hz i; positivity))
  have hweight : N^2 ≤ (∑ i, (1+2*z i)*a i^2) * C := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _
      have := hz i
      positivity
    · intro i _
      have := hz i
      exact div_nonneg (hb i) (by positivity)
    · intro i _
      have hd : 0 < 1+2*z i := by have := hz i; positivity
      rw [mul_pow, Real.sq_sqrt (hb i)]
      apply le_of_eq
      field_simp
  have hsum : (∑ i, (1+2*z i)*a i^2) = A+2*R := by
    simp [A, R, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsum] at hweight
  have hRC : R^2 ≤ U*V := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun i ↦ a i^2)
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz i) (sq_nonneg _)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsquare : (∑ i, (a i^2 - A*z i)^2) = V - 2*A*R + A^2*U := by
    simp_rw [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [V, R, U]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hs := Finset.sum_nonneg (s := Finset.univ) (f := fun i ↦ (a i^2-A*z i)^2)
    (fun i _ ↦ sq_nonneg _)
  rw [hsquare] at hs
  have hgram : (A+2*R)^2 ≤ (1+2*U)*(A^2+2*V) := by nlinarith
  have hfour := (sq_le_sq₀ (sq_nonneg N) (mul_nonneg (by positivity : 0 ≤ A+2*R) hC)).2 hweight
  have hcombine := mul_le_mul_of_nonneg_right hgram (sq_nonneg C)
  have hv : (∑ i, a i^4) = V := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hv]
  change N^4 ≤ (1+2*U)*C^2*(A^2+2*V)
  calc
    N^4 = (N^2)^2 := by ring
    _ ≤ ((A+2*R)*C)^2 := hfour
    _ = (A+2*R)^2*C^2 := by ring
    _ ≤ (1+2*U)*(A^2+2*V)*C^2 := hcombine
    _ = _ := by ring

/-- Finite-support refinement of the reciprocal bound. The cap may be
strictly below the root second moment. -/
theorem tail_probe_with_cap {ι : Type*} [Fintype ι] (b : ι → ℝ) (S L y C : ℝ)
    (hL : 0 < L) (hy : 0 ≤ y) (hC : 0 ≤ C)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ C)
    (hmass : ∑ i, b i = S) (hmom : ∑ i, b i^2 = L^2) :
    (∑ i, b i / (1+2*(y*b i/L))) ≤ S - 2*y*L/(1+2*(y*C/L)) := by
  have hd : 0 < 1+2*(y*C/L) := by positivity
  have hi (i : ι) : 0 < 1+2*(y*b i/L) := by have := (hb i).1; positivity
  have hpoint (i : ι) : b i / (1+2*(y*b i/L)) ≤
      b i - (2*y/(L*(1+2*(y*C/L))))*b i^2 := by
    have hratio : y*b i/L ≤ y*C/L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i).2 hy) hL.le
    have hden : 1+2*(y*b i/L) ≤ 1+2*(y*C/L) := by linarith
    have h₁ : (2*(y*b i/L)*b i) / (1+2*(y*C/L)) ≤
        (2*(y*b i/L)*b i) / (1+2*(y*b i/L)) :=
      div_le_div_of_nonneg_left (by have := (hb i).1; positivity) (hi i) hden
    have he : b i / (1+2*(y*b i/L)) =
        b i - (2*(y*b i/L)*b i)/(1+2*(y*b i/L)) := by
      rw [eq_sub_iff_add_eq, ← add_div]
      apply (div_eq_iff (hi i).ne').2
      ring
    have he' : (2*(y*b i/L)*b i)/(1+2*(y*C/L)) =
        (2*y/(L*(1+2*(y*C/L))))*b i^2 := by
      field_simp [hL.ne', hd.ne']
    rw [he, ← he']
    exact sub_le_sub_left h₁ _
  calc
    _ ≤ ∑ i, (b i - (2*y/(L*(1+2*(y*C/L))))*b i^2) :=
      Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, hmom]
      field_simp

/-- Proportional tail probes recover the diffuse-tail bound directly. -/
theorem tail_probe {ι : Type*} [Fintype ι] (b : ι → ℝ) (S L y : ℝ)
    (hL : 0 < L) (hy : 0 ≤ y) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ L)
    (hmass : ∑ i, b i = S) (hmom : ∑ i, b i^2 = L^2) :
    (∑ i, b i / (1+2*(y*b i/L))) ≤ S-L+L/(1+2*y) := by
  have h := tail_probe_with_cap b S L y L hL hy hL.le hb hmass hmom
  rw [show y*L/L = y from mul_div_cancel_right₀ y hL.ne'] at h
  have e : S-2*y*L/(1+2*y) = S-L+L/(1+2*y) := by
    have : 0 < 1+2*y := by positivity
    field_simp
    ring
  exact h.trans_eq e

/-- Finite-dimensional split-tail bound with any certified tail cap. -/
theorem split_tail_fourth_with_cap {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (a₀ m S L x y C : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hL : 0 < L) (hC : 0 ≤ C) (hb : ∀ i, 0 ≤ b i)
    (hcap : ∀ i, b i ≤ C)
    (hmass : ∑ i, b i = S) (hmom : ∑ i, b i^2 = L^2) :
    (a₀*Real.sqrt m + ∑ i, a i*Real.sqrt (b i))^4 ≤
      (1+2*x^2+2*y^2) * (m/(1+2*x)+(S - 2*y*L/(1+2*(y*C/L))))^2 *
        ((a₀^2+∑ i, a i^2)^2 + 2*(a₀^4+∑ i, a i^4)) := by
  have hh := dual_probe (fun i : Option ι ↦ i.elim a₀ a)
    (fun i : Option ι ↦ i.elim m b) (fun i : Option ι ↦ i.elim x (fun j ↦ y*b j/L))
    (fun i ↦ by cases i with | none => exact hm | some j => exact hb j)
    (fun i ↦ by cases i with | none => exact hx | some j => exact div_nonneg (mul_nonneg hy (hb j)) hL.le)
  simp only [Fintype.sum_option, Option.elim] at hh
  have hnorm : (∑ i, (y*b i/L)^2) = y^2 := by
    calc
      _ = (y/L)^2 * ∑ i, b i^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hmom]; field_simp
  rw [hnorm, show 1+2*(x^2+y^2) = 1+2*x^2+2*y^2 by ring] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply pow_le_pow_left₀
  · apply add_nonneg
    · exact div_nonneg hm (by positivity)
    · exact Finset.sum_nonneg fun i _ ↦ div_nonneg (hb i) (by have := hb i; positivity)
  · have h := tail_probe_with_cap b S L y C hL hy hC (fun i ↦ ⟨hb i, hcap i⟩) hmass hmom
    linarith

/-- Finite-dimensional split-tail bound, in Gaussian units. Proportional probes
    replace moment maximization and zero-padding. -/
theorem split_tail_fourth {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (a₀ m S L x y : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hL : 0 < L) (hb : ∀ i, 0 ≤ b i)
    (hmass : ∑ i, b i = S) (hmom : ∑ i, b i^2 = L^2) :
    (a₀*Real.sqrt m + ∑ i, a i*Real.sqrt (b i))^4 ≤
      (1+2*x^2+2*y^2) * (m/(1+2*x)+L/(1+2*y)+(S-L))^2 *
        ((a₀^2+∑ i, a i^2)^2 + 2*(a₀^4+∑ i, a i^4)) := by
  have hcap (i : ι) : b i ≤ L := by
    apply (sq_le_sq₀ (hb i) hL.le).1
    rw [← hmom]
    exact Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ b j^2)
      (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i)
  have h := split_tail_fourth_with_cap a b a₀ m S L x y L hm hx hy hL hL.le
    hb hcap hmass hmom
  rw [show y*L/L = y from mul_div_cancel_right₀ y hL.ne'] at h
  have e : S-2*y*L/(1+2*y) = L/(1+2*y)+(S-L) := by
    have : 0 < 1+2*y := by positivity
    field_simp
    ring
  simpa only [e, ← add_assoc] using h

/-- Cauchy on the coordinates other than i bounds the maximal tail weight.
The number k may upper-bound the number of coordinates. -/
theorem tail_weight_cap {ι : Type*} [Fintype ι] (b : ι → ℝ) (S L k : ℝ) (i : ι)
    (hk : 0 < k) (hcard : (Fintype.card ι : ℝ) ≤ k)
    (hmass : ∑ j, b j = S) (hmom : ∑ j, b j^2 = L^2) :
    b i ≤ (S + Real.sqrt ((k-1)*(k*L^2-S^2))) / k := by
  classical
  let t := Finset.univ.erase i
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have ht₁ : (∑ j ∈ t, b j) = S-b i := by
    have h := Finset.sum_erase_add (s := Finset.univ) b hi
    rw [hmass] at h
    dsimp [t]
    linarith
  have ht₂ : (∑ j ∈ t, b j^2) = L^2-b i^2 := by
    have h := Finset.sum_erase_add (s := Finset.univ) (fun j ↦ b j^2) hi
    rw [hmom] at h
    dsimp [t]
    linarith
  have hn : (t.card : ℝ) ≤ k-1 := by
    have h := Finset.card_erase_add_one hi
    have h' : (t.card : ℝ)+1 = Fintype.card ι := by
      exact_mod_cast (show t.card+1 = Fintype.card ι from h.trans Finset.card_univ)
    linarith
  have hnon : 0 ≤ L^2-b i^2 := by
    rw [← ht₂]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ ↦ (1:ℝ)) b
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [ht₁, ht₂] at h
  have hc := h.trans (mul_le_mul_of_nonneg_right hn hnon)
  have hs : (k*b i-S)^2 ≤ (k-1)*(k*L^2-S^2) := by
    have h' := mul_le_mul_of_nonneg_left hc hk.le
    nlinarith
  have hroot : 0 ≤ (k-1)*(k*L^2-S^2) := (sq_nonneg _).trans hs
  have hr : k*b i-S ≤ Real.sqrt ((k-1)*(k*L^2-S^2)) := by
    by_cases hh : 0 ≤ k*b i-S
    · apply (sq_le_sq₀ hh (Real.sqrt_nonneg _)).1
      rwa [Real.sq_sqrt hroot]
    · exact (le_of_not_ge hh).trans (Real.sqrt_nonneg _)
  apply (le_div_iff₀ hk).2
  linarith


end HardyDirectDual

#print axioms HardyDirectDual.dual_probe
#print axioms HardyDirectDual.tail_probe


#print axioms HardyDirectDual.split_tail_fourth

#print axioms HardyDirectDual.tail_probe_with_cap
#print axioms HardyDirectDual.tail_weight_cap

#print axioms HardyDirectDual.split_tail_fourth_with_cap
