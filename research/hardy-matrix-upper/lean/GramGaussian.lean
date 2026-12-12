module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace HardyGram

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

noncomputable def gramCoordinates (T : E →ₗ[ℝ] F) {n : ℕ}
    (hn : Module.finrank ℝ E = n) : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr

theorem image_norm_sq (T : E →ₗ[ℝ] F) {n : ℕ}
    (hn : Module.finrank ℝ E = n) (x : E) :
    ‖T x‖ ^ 2 = ∑ i : Fin n, (T.singularValues i.val * gramCoordinates T hn x i) ^ 2 := by
  let G : E →ₗ[ℝ] E := T.adjoint ∘ₗ T
  have hs : G.IsSymmetric := T.isSymmetric_adjoint_comp_self
  let b := hs.eigenvectorBasis hn
  calc
    ‖T x‖ ^ 2 = ⟪x, G x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      exact (T.adjoint_inner_right x (T x)).symm
    _ = ∑ i : Fin n, ⟪x, b i⟫_ℝ * ⟪b i, G x⟫_ℝ := (b.sum_inner_mul_inner x (G x)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (b i) x, ← b.repr_apply_apply, ← b.repr_apply_apply,
        hs.eigenvectorBasis_apply_self_apply hn]
      change b.repr x i * (hs.eigenvalues hn i * b.repr x i) =
        (T.singularValues i.val * b.repr x i) ^ 2
      rw [← T.sq_singularValues_fin hn]
      ring

variable [MeasurableSpace E] [BorelSpace E]

theorem gaussian_image_norm_sq_law (T : E →ₗ[ℝ] F) {n : ℕ}
    (hn : Module.finrank ℝ E = n) :
    (stdGaussian E).map (fun x => ‖T x‖ ^ 2) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun x => ∑ i : Fin n, (T.singularValues i.val * x i) ^ 2) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => ∑ i : Fin n, (T.singularValues i.val * x i) ^ 2
  have hm : Measurable φ := by
    fun_prop
  change _ = (stdGaussian (EuclideanSpace ℝ (Fin n))).map φ
  rw [← stdGaussian_map (gramCoordinates T hn), Measure.map_map hm
    (gramCoordinates T hn).continuous.measurable]
  congr 1
  funext x
  exact image_norm_sq T hn x

#print axioms HardyGram.image_norm_sq
#print axioms HardyGram.gaussian_image_norm_sq_law
end HardyGram
