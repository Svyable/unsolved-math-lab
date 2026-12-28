import EccentricPolyaFinite

noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1200000

variable {q p : ℝ → ℝ} {a b : ℝ} {n : ℕ}

theorem freeTrials (ab : a < b) (cq : Continuous q) (m : Modes q a b n false) :
    Negative false q a b n := by
  refine ⟨m.U,m.V,fun z => ⟨?_,by simp,m.negative ab cq z⟩⟩
  obtain ⟨cv,du⟩ := m.regular z
  refine ⟨cv.intervalIntegrable_of_Icc ab.le,(cv.pow 2).intervalIntegrable_of_Icc ab.le,
    fun t ht => (du t ht).continuousAt.continuousWithinAt,?_⟩
  intro x hx
  rw [integral_eq_sub_of_hasDerivAt (f := mix z m.U)
    (fun t ht => du t (Icc_subset_Icc le_rfl hx.2 (by rwa [uIcc_of_le hx.1] at ht)))
    ((cv.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)]
  ring

/-- Every finite strict classical Neumann spectrum gives a strictly
negative subspace of its full size in the free physical form domain. -/
theorem spectralTrials (ab : a < b) (cq : Continuous q) (fin : (negativeN q a b).Finite) :
    (negativeN q a b).ncard ≤ (index false q a b).toNat := by
  let := fin.fintype
  let j : Fin (negativeN q a b).ncard ≃ negativeN q a b :=
    (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard _)).symm
  let E i := (j i).val
  have h i : E i ∈ negativeN q a b := (j i).property
  choose w left right live using fun i => (h i).2
  let m : Modes q a b (negativeN q a b).ncard false :=
    ⟨E,fun i => (h i).1,fun _ _ e => j.injective (Subtype.ext e),w,left,right,live⟩
  have le : ((negativeN q a b).ncard : ℕ∞) ≤ index false q a b :=
    le_iSup_of_le _ (le_iSup_of_le (freeTrials ab cq m) le_rfl)
  simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat le (finiteIndex ab cq false)

theorem indexMono (ab : a < b) (cp : Continuous p) (cq : Continuous q)
    (le : ∀ t ∈ Icc a b, p t ≤ q t) :
    (index false p a b).toNat ≤ (index false q a b).toNat := by
  apply ENat.toNat_le_toNat _ (finiteIndex ab cq false)
  refine iSup_le fun n => iSup_le fun h => le_iSup_of_le n (le_iSup_of_le ?_ le_rfl)
  obtain ⟨U,V,trial⟩ := h
  refine ⟨U,V,fun z => ⟨(trial z).1,by simp,?_⟩⟩
  intro nz
  obtain ⟨⟨_,iv,cu,_⟩,_,neg⟩ := trial z
  refine lt_of_le_of_lt ?_ (neg nz)
  have ci (f : ℝ → ℝ) (cf : Continuous f) :
      IntervalIntegrable (fun x => mix z V x ^ 2 - f x * mix z U x ^ 2) volume a b :=
    iv.sub ((cf.continuousOn.mul (cu.pow 2)).intervalIntegrable_of_Icc ab.le)
  exact integral_mono_on ab.le (ci q cq) (ci p cp) (fun t ht =>
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (le t ht) (sq_nonneg _)))

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.spectralTrials
#print axioms EccentricPolya.Shoot.indexMono
