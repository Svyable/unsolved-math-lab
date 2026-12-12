module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace QuantumEqualizer

variable {E I : Type*} [Fintype E]

def score (p A : E → ℝ) : ℝ := ∑ e, p e * A e

theorem observedExpansion_equalizes (C : Finset I) (mode : I → E → ℝ)
    (c : I → ℝ) (p q A : E → ℝ)
    (hA : ∀ e, A e = ∑ j ∈ C, c j * mode j e)
    (hcal : ∀ j ∈ C, score p (mode j) = score q (mode j)) :
    score p A = score q A := by
  have expand (r : E → ℝ) : score r A = ∑ j ∈ C, c j * score r (mode j) := by
    unfold score
    simp_rw [hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [expand p, expand q]
  exact Finset.sum_congr rfl fun j hj => congrArg (c j * ·) (hcal j hj)

def perturb (p v : E → ℝ) (ε : ℝ) (e : E) : ℝ := p e + ε * v e

theorem perturb_score (p v A : E → ℝ) (ε : ℝ) :
    score (perturb p v ε) A = score p A + ε * score v A := by
  unfold score perturb
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem invisibleMode_separates (C : Finset I) (mode : I → E → ℝ)
    (p v A : E → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hp : ∀ e, ε ≤ p e)
    (hv : ∀ e, -1 ≤ v e) (hnorm : ∑ e, p e = 1) (hzero : ∑ e, v e = 0)
    (horth : ∀ j ∈ C, score v (mode j) = 0) (hA : score v A ≠ 0) :
    ∃ q : E → ℝ, (∀ e, 0 ≤ q e) ∧ (∑ e, q e = 1) ∧
      (∀ j ∈ C, score q (mode j) = score p (mode j)) ∧ score q A ≠ score p A := by
  refine ⟨perturb p v ε, ?_, ?_, ?_, ?_⟩
  · intro e
    unfold perturb
    have hh := mul_le_mul_of_nonneg_left (hv e) hε.le
    rw [mul_neg_one] at hh
    exact (neg_le_iff_add_nonneg'.mp ((neg_le_neg (hp e)).trans hh))
  · unfold perturb
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnorm, hzero, mul_zero, add_zero]
  · intro j hj
    rw [perturb_score, horth j hj, mul_zero, add_zero]
  · rw [perturb_score]
    intro he
    have hz : ε * score v A = 0 := add_left_cancel (he.trans (add_zero _).symm)
    exact (mul_ne_zero hε.ne' hA) hz

theorem nonlinearPolynomial_positive (x t : ℝ) (hx : 0 < x) (ht : 1 < t) :
    0 < x^5 * (t^4 + 2*t^3 - 4*t^2 - 2*t + 3) := by
  rw [show t^4 + 2*t^3 - 4*t^2 - 2*t + 3 = (t - 1)^2 * (t + 1) * (t + 3) by ring]
  have ht0 := zero_lt_one.trans ht
  exact mul_pos (pow_pos hx _) (mul_pos (mul_pos (pow_pos (sub_pos.mpr ht) _)
    (add_pos ht0 zero_lt_one)) (add_pos ht0 (by norm_num)))

theorem sum_zero_of_signFlip (f : E → ℝ) (σ : E ≃ E)
    (h : ∀ e, f (σ e) = -(f e)) : ∑ e, f e = 0 := by
  have he := Equiv.sum_comp σ f
  simp_rw [h, Finset.sum_neg_distrib] at he
  have hz : (∑ e, f e) + (∑ e, f e) = 0 := by
    conv_lhs => lhs; rw [← neg_neg (∑ e, f e), he]
    rw [neg_add_cancel]
  rw [← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Both directions once the Fourier expansion and orthogonality have been supplied. -/
theorem calibration_equalizer_iff [Fintype I] (C : Finset I) [DecidablePred (· ∈ C)]
    (mode : I → E → ℝ) (p A : E → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hp : ∀ e, ε ≤ p e) (hnorm : ∑ e, p e = 1)
    (hexpand : ∀ e, A e = ∑ j, score (mode j) A * mode j e)
    (hbounded : ∀ j ∉ C, ∀ e, -1 ≤ mode j e)
    (hzero : ∀ j ∉ C, ∑ e, mode j e = 0)
    (horth : ∀ j ∉ C, ∀ k ∈ C, score (mode j) (mode k) = 0) :
    (∀ q : E → ℝ, (∀ e, 0 ≤ q e) → (∑ e, q e = 1) →
      (∀ j ∈ C, score q (mode j) = score p (mode j)) → score q A = score p A) ↔
      ∀ j ∉ C, score (mode j) A = 0 := by
  constructor
  · intro he j hj
    by_contra hne
    obtain ⟨q, hq, hsum, hcal, hdiff⟩ :=
      invisibleMode_separates C mode p (mode j) A ε hε hp (hbounded j hj)
        hnorm (hzero j hj) (horth j hj) hne
    exact hdiff (he q hq hsum hcal)
  · intro h q hq hsum hcal
    apply observedExpansion_equalizes C mode (fun j => score (mode j) A) q p A _ hcal
    intro e
    rw [hexpand e]
    symm
    apply Finset.sum_subset (Finset.subset_univ C)
    intro j _ hj
    rw [h j hj, zero_mul]

#print axioms calibration_equalizer_iff
#print axioms sum_zero_of_signFlip
#print axioms observedExpansion_equalizes
#print axioms perturb_score
#print axioms invisibleMode_separates
#print axioms nonlinearPolynomial_positive

end QuantumEqualizer
