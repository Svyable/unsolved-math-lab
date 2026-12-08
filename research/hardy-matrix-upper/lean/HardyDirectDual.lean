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

/-- Proportional tail probes recover the diffuse-tail bound directly. -/
theorem tail_probe {ι : Type*} [Fintype ι] (b : ι → ℝ) (S L y : ℝ)
    (hL : 0 < L) (hy : 0 ≤ y) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ L)
    (hmass : ∑ i, b i = S) (hmom : ∑ i, b i^2 = L^2) :
    (∑ i, b i / (1+2*(y*b i/L))) ≤ S-L+L/(1+2*y) := by
  have hd : 0 < 1+2*y := by positivity
  have hi (i : ι) : 0 < 1+2*(y*b i/L) := by have := (hb i).1; positivity
  have hpoint (i : ι) : b i / (1+2*(y*b i/L)) ≤
      b i - (2*y/(L*(1+2*y)))*b i^2 := by
    have hratio : y*b i/L ≤ y := (div_le_iff₀ hL).2 (mul_le_mul_of_nonneg_left (hb i).2 hy)
    have hden : 1+2*(y*b i/L) ≤ 1+2*y := by linarith
    have h₁ : (2*(y*b i/L)*b i) / (1+2*y) ≤ (2*(y*b i/L)*b i) / (1+2*(y*b i/L)) :=
      div_le_div_of_nonneg_left (by have := (hb i).1; positivity) (hi i) hden
    have he : b i / (1+2*(y*b i/L)) =
        b i - (2*(y*b i/L)*b i)/(1+2*(y*b i/L)) := by
      rw [eq_sub_iff_add_eq, ← add_div]
      apply (div_eq_iff (hi i).ne').2
      ring
    have he' : (2*(y*b i/L)*b i)/(1+2*y) = (2*y/(L*(1+2*y)))*b i^2 := by
      field_simp [hL.ne', hd.ne']
    rw [he, ← he']
    exact sub_le_sub_left h₁ _
  calc
    _ ≤ ∑ i, (b i - (2*y/(L*(1+2*y)))*b i^2) := Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, hmom]
      field_simp
      ring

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
  · have h := tail_probe b S L y hL hy (fun i ↦ ⟨hb i, hcap i⟩) hmass hmom
    linarith

end HardyDirectDual

#print axioms HardyDirectDual.dual_probe
#print axioms HardyDirectDual.tail_probe


#print axioms HardyDirectDual.split_tail_fourth
