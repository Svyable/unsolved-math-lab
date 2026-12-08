module

public import Alignment
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open scoped BigOperators Matrix
open Matrix

namespace HardyAlignment

private lemma product_orthogonal {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℝ)
    (uL : Uᵀ * U = 1) (uR : U * Uᵀ = 1)
    (wL : Wᵀ * W = 1) (wR : W * Wᵀ = 1) :
    (Uᵀ * W) * (Uᵀ * W)ᵀ = 1 ∧ (Uᵀ * W)ᵀ * (Uᵀ * W) = 1 := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  constructor
  · calc
      Uᵀ * W * (Wᵀ * U) = Uᵀ * ((W * Wᵀ) * U) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [wR, one_mul, uL]
  · calc
      Wᵀ * U * (Uᵀ * W) = Wᵀ * ((U * Uᵀ) * W) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [uR, one_mul, wL]

private lemma row_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M * Mᵀ = 1) (i : Fin n) :
    (∑ j, (M i j)^2) = 1 := by
  have h' := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i i) h
  simpa [Matrix.mul_apply, pow_two] using h'

private lemma col_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : Mᵀ * M = 1) (j : Fin n) :
    (∑ i, (M i j)^2) = 1 := by
  have h' := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j j) h
  simpa [Matrix.mul_apply, pow_two] using h'

/-- Expand the Frobenius pairing in two supplied pairs of singular-vector coordinates. -/
theorem trace_svd_overlap {n : ℕ} (a b : Fin n → ℝ)
    (U V W Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace ((U * Matrix.diagonal a * Vᵀ)ᵀ * (W * Matrix.diagonal b * Zᵀ)) =
      ∑ i : Fin n, ∑ j : Fin n, a i * b j * ((Uᵀ * W) i j * (Vᵀ * Z) i j) := by
  calc
    _ = Matrix.trace (V * (Matrix.diagonal a * (Uᵀ * W) * Matrix.diagonal b * Zᵀ)) := by
      simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    _ = Matrix.trace (Matrix.diagonal a * (Uᵀ * W) * Matrix.diagonal b * (Zᵀ * V)) := by
      rw [Matrix.trace_mul_comm V]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      apply Finset.sum_congr rfl
      intro j _
      have h : (Zᵀ * V) j i = (Vᵀ * Z) i j := by
        rw [← Matrix.transpose_apply (Zᵀ * V), Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [h]
      ring

/-- The trace bound with orthogonal factors supplied explicitly. -/
theorem trace_svd_alignment {n : ℕ} (a b : ℕ → ℝ) (ha : Antitone a) (hb : Antitone b)
    (han : a n = 0) (hbn : b n = 0) (U V W Z : Matrix (Fin n) (Fin n) ℝ)
    (uL : Uᵀ * U = 1) (uR : U * Uᵀ = 1)
    (vL : Vᵀ * V = 1) (vR : V * Vᵀ = 1)
    (wL : Wᵀ * W = 1) (wR : W * Wᵀ = 1)
    (zL : Zᵀ * Z = 1) (zR : Z * Zᵀ = 1) :
    |Matrix.trace ((U * Matrix.diagonal (fun i : Fin n => a i) * Vᵀ)ᵀ *
      (W * Matrix.diagonal (fun i : Fin n => b i) * Zᵀ))| ≤ ∑ i : Fin n, a i * b i := by
  rw [trace_svd_overlap]
  have pu := product_orthogonal U W uL uR wL wR
  have pv := product_orthogonal V Z vL vR zL zR
  exact ordered_overlap a b ha hb han hbn (Uᵀ * W) (Vᵀ * Z)
    (row_sq pu.1) (row_sq pv.1) (col_sq pu.2) (col_sq pv.2)

/-- Orthogonal left multiplication preserves the coordinate Euclidean pairing. -/
theorem dotProduct_orthogonal_mulVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (x y : Fin n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  calc
    _ = x ⬝ᵥ Qᵀ *ᵥ (Q *ᵥ y) := by
      rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    _ = _ := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- The squared norm of an image reduces to that of the diagonal image in rotated coordinates. -/
theorem svd_image_sq {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) (a x : Fin n → ℝ) :
    let y := (U * Matrix.diagonal a * Vᵀ) *ᵥ x
    let z := Matrix.diagonal a *ᵥ (Vᵀ *ᵥ x)
    y ⬝ᵥ y = z ⬝ᵥ z := by
  dsimp only
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_orthogonal_mulVec U hU]

/-- The trace comparison is attained by the two diagonal matrices. -/
theorem diagonal_alignment_attained {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |Matrix.trace ((Matrix.diagonal a)ᵀ * Matrix.diagonal b)| = ∑ i, a i * b i := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq]
  exact abs_of_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (hb i)))

/-- Orthogonal matrices act as Euclidean linear isometric equivalences. -/
noncomputable def orthogonalEuclideanEquiv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hL : Qᵀ * Q = 1) (hR : Q * Qᵀ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  let I : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := Q.toEuclideanLin
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        simp only [EuclideanSpace.real_norm_sq_eq, Matrix.toLpLin_apply]
        simpa only [dotProduct, pow_two] using
          dotProduct_orthogonal_mulVec Q hL (WithLp.ofLp x) (WithLp.ofLp x) }
  refine LinearIsometryEquiv.ofSurjective I (fun y => ⟨Qᵀ.toEuclideanLin y, ?_⟩)
  change Q.toEuclideanLin (Qᵀ.toEuclideanLin y) = y
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hR]

/-- Standard real Gaussian law is invariant under a supplied orthogonal matrix. -/
theorem stdGaussian_map_orthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hL : Qᵀ * Q = 1) (hR : Q * Qᵀ = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map Q.toEuclideanLin =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.stdGaussian_map (orthogonalEuclideanEquiv Q hL hR)

/-- Orthogonal right multiplication does not change any measurable Gaussian observable. -/
theorem integral_stdGaussian_orthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hL : Qᵀ * Q = 1) (hR : Q * Qᵀ = 1)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : Measurable φ) :
    (∫ x, φ (Q.toEuclideanLin x) ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, φ x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hQ : Measurable Q.toEuclideanLin := Q.toEuclideanLin.continuous_of_finiteDimensional.measurable
  calc
    _ = ∫ x, φ x ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
        Q.toEuclideanLin) := (MeasureTheory.integral_map hQ.aemeasurable hφ.aestronglyMeasurable).symm
    _ = _ := by rw [stdGaussian_map_orthogonal Q hL hR]

/-- Gaussian image-norm observables reduce to the diagonal factor. -/
theorem integral_stdGaussian_svd {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ)
    (uL : Uᵀ * U = 1)
    (vL : Vᵀ * V = 1) (vR : V * Vᵀ = 1) (a : Fin n → ℝ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) :
    (∫ x, φ ‖(U * Matrix.diagonal a * Vᵀ).toEuclideanLin x‖
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) =
    ∫ x, φ ‖(Matrix.diagonal a).toEuclideanLin x‖
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hn (x : EuclideanSpace ℝ (Fin n)) :
      ‖(U * Matrix.diagonal a * Vᵀ).toEuclideanLin x‖ =
        ‖(Matrix.diagonal a).toEuclideanLin (Vᵀ.toEuclideanLin x)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.real_norm_sq_eq, Matrix.toLpLin_apply]
    simpa only [dotProduct, pow_two, ← Matrix.mulVec_mulVec] using
      svd_image_sq U V uL a (WithLp.ofLp x)
  simp_rw [hn]
  have hD : Continuous (Matrix.diagonal a).toEuclideanLin :=
    (Matrix.diagonal a).toEuclideanLin.continuous_of_finiteDimensional
  exact integral_stdGaussian_orthogonal Vᵀ
    (by simpa using vR) (by simpa using vL)
    (fun x => φ ‖(Matrix.diagonal a).toEuclideanLin x‖)
    (hφ.comp hD.norm.measurable)

end HardyAlignment

#print axioms HardyAlignment.trace_svd_overlap
#print axioms HardyAlignment.trace_svd_alignment

#print axioms HardyAlignment.dotProduct_orthogonal_mulVec
#print axioms HardyAlignment.svd_image_sq
#print axioms HardyAlignment.diagonal_alignment_attained
#print axioms HardyAlignment.stdGaussian_map_orthogonal
#print axioms HardyAlignment.integral_stdGaussian_orthogonal
#print axioms HardyAlignment.integral_stdGaussian_svd
