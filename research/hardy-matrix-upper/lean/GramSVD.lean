module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TraceAlignment

@[expose] public section

open scoped InnerProductSpace Matrix
open Matrix MeasureTheory

namespace HardyGram

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem exists_ordered_singular_bases (T : E →ₗ[ℝ] F) {n : ℕ}
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n) :
    ∃ v : OrthonormalBasis (Fin n) ℝ E, ∃ u : OrthonormalBasis (Fin n) ℝ F,
      ∀ i, T (v i) = T.singularValues i.val • u i := by
  classical
  let hs := T.isSymmetric_adjoint_comp_self
  let v := hs.eigenvectorBasis hE
  let s : Fin n → ℝ := fun i => T.singularValues i.val
  have hgram (i j : Fin n) :
      ⟪T (v i), T (v j)⟫_ℝ = if i = j then s j ^ 2 else 0 := by
    rw [← T.adjoint_inner_right, ← LinearMap.comp_apply, hs.apply_eigenvectorBasis hE j]
    change ⟪v i, (hs.eigenvalues hE j) • v j⟫_ℝ = _
    rw [← T.sq_singularValues_fin hE, real_inner_smul_right,
      orthonormal_iff_ite.mp v.orthonormal]
    split <;> simp [s]
  let w : Fin n → F := fun i => (s i)⁻¹ • T (v i)
  let I : Set (Fin n) := {i | s i ≠ 0}
  have hw : Orthonormal ℝ (I.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪w i.val, w j.val⟫_ℝ = _
    simp only [w, real_inner_smul_left, real_inner_smul_right, hgram]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl]
      have hn : s i.val ≠ 0 := i.property
      field_simp
    · rw [if_neg hij, if_neg (fun h => hij (Subtype.ext h))]
      ring
  obtain ⟨u, hu⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simpa using hF)
  refine ⟨v, u, fun i => ?_⟩
  by_cases hi : s i = 0
  · have h0 := hgram i i
    have hz : T (v i) = 0 := by simpa [hi] using h0
    change T (v i) = s i • u i
    simp [hi, hz]
  · rw [hu i hi]
    change T (v i) = s i • ((s i)⁻¹ • T (v i))
    rw [smul_smul, mul_inv_cancel₀ hi, one_smul]

omit [FiniteDimensional ℝ E] in
private theorem basis_toMatrix_transpose {n : ℕ}
    (a b : OrthonormalBasis (Fin n) ℝ E) :
    (a.toBasis.toMatrix b)ᵀ = b.toBasis.toMatrix a := by
  ext i j
  simp only [Matrix.transpose_apply, Module.Basis.toMatrix_apply]
  change a.repr (b i) j = b.repr (a j) i
  rw [a.repr_apply_apply, b.repr_apply_apply, real_inner_comm]

/-- Every real square matrix admits an ordered factorization on the pinned Mathlib spectrum. -/
theorem matrix_ordered_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U V : Matrix (Fin n) (Fin n) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      A = U * Matrix.diagonal (fun i : Fin n => A.toEuclideanLin.singularValues i.val) * Vᵀ := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  obtain ⟨v, u, h⟩ := exists_ordered_singular_bases A.toEuclideanLin hn hn
  let U := b.toBasis.toMatrix u
  let V := b.toBasis.toMatrix v
  have diagonal_eq : LinearMap.toMatrix v.toBasis u.toBasis A.toEuclideanLin =
      Matrix.diagonal (fun i : Fin n => A.toEuclideanLin.singularValues i.val) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change u.toBasis.repr (A.toEuclideanLin (v j)) i = _
    rw [h]
    by_cases hij : i = j <;> simp [hij]
  have hA : LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin _ _ A
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial] using b.toMatrix_orthonormalBasis_conjTranspose_mul_self u
  · simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial] using b.toMatrix_orthonormalBasis_self_mul_conjTranspose u
  · simpa [V, Matrix.conjTranspose_eq_transpose_of_trivial] using b.toMatrix_orthonormalBasis_conjTranspose_mul_self v
  · simpa [V, Matrix.conjTranspose_eq_transpose_of_trivial] using b.toMatrix_orthonormalBasis_self_mul_conjTranspose v
  · rw [← diagonal_eq]
    change A = b.toBasis.toMatrix u * _ * (b.toBasis.toMatrix v)ᵀ
    rw [basis_toMatrix_transpose]
    exact hA.symm.trans (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      b.toBasis v.toBasis b.toBasis u.toBasis A.toEuclideanLin).symm

/-- Von Neumann's absolute trace bound without supplied factors. -/
theorem trace_ordered_singular_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    |Matrix.trace (Aᵀ * B)| ≤
      ∑ i : Fin n, A.toEuclideanLin.singularValues i.val * B.toEuclideanLin.singularValues i.val := by
  obtain ⟨U, V, hU, hU', hV, hV', hA⟩ := matrix_ordered_factorization A
  obtain ⟨W, Z, hW, hW', hZ, hZ', hB⟩ := matrix_ordered_factorization B
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  conv_lhs => rw [hA, hB]
  exact HardyAlignment.trace_svd_alignment _ _
    A.toEuclideanLin.singularValues_antitone B.toEuclideanLin.singularValues_antitone
    (A.toEuclideanLin.singularValues_of_finrank_le hn.le)
    (B.toEuclideanLin.singularValues_of_finrank_le hn.le)
    U V W Z hU hU' hV hV' hW hW' hZ hZ'

/-- Every measurable Gaussian radial observable transfers to the ordered diagonal. -/
theorem integral_stdGaussian_ordered_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) :
    (∫ x, φ ‖A.toEuclideanLin x‖
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, φ ‖(Matrix.diagonal (fun i : Fin n =>
          A.toEuclideanLin.singularValues i.val)).toEuclideanLin x‖
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨U, V, hU, _, hV, hV', hA⟩ := matrix_ordered_factorization A
  conv_lhs => rw [hA]
  exact HardyAlignment.integral_stdGaussian_svd U V hU hV hV' _ φ hφ

#print axioms exists_ordered_singular_bases
#print axioms matrix_ordered_factorization
#print axioms trace_ordered_singular_le
#print axioms integral_stdGaussian_ordered_diagonal
end HardyGram
