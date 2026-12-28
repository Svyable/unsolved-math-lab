import PolyaLowGram

/-!
# Native third and fourth Pólya indices from the archived exact budgets

No new determinant estimates: use the original EccentricPolya.nestedTrials
and fiveModeCertificate, whose arithmetic is now connected to actual
mass/energy integration and the donor's native complex min–max.
-/
noncomputable section
set_option maxHeartbeats 10000000
open Set Filter MeasureTheory Complex
open scoped ENNReal
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya

private theorem actualHole (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    EccentricPolya.Hole r d := by
  have h1 : r<1 := by linarith [abs_nonneg d]
  refine ⟨hr,h1,?_⟩
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr (by linarith)

private theorem thirdPositive (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (a : Fin 4 → ℝ) (ha : a≠0) :
    0<coefficientForm (fun i j => lowM d r (Fin.castSucc i) (Fin.castSucc j))
      (fun i j => lowK d r (Fin.castSucc i) (Fin.castSucc j)) (12/(1-r^2)) a := by
  have h := actualHole d r hr hfit
  have hq : 0<1-r^2 := areaPos h
  have hn : (a 0≠0 ∨ a 1≠0) ∨ a 2≠0 ∨ a 3≠0 := by
    by_contra! hh
    apply ha
    funext i
    fin_cases i
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2.1
    · exact hh.2.2
  have ht := (nestedTrials h).2.2 (a 0) (a 1) (a 2) (a 3) hn
  unfold EccentricPolya.trial at ht
  have heq : coefficientForm (fun i j => lowM d r (Fin.castSucc i) (Fin.castSucc j))
      (fun i j => lowK d r (Fin.castSucc i) (Fin.castSucc j)) (12/(1-r^2)) a =
    Real.pi/(6*(1-r^2)) *
      (3*(diskMass24 1 0 (a 0) (a 1) (a 2) (a 3) -
        diskMass24 r d (a 0) (a 1) (a 2) (a 3)) -
      3*A r*(diskEnergy2 1 0 (a 1) (a 2) (a 3) -
        diskEnergy2 r d (a 1) (a 2) (a 3))) := by
    simp [coefficientForm,Fin.sum_univ_succ,lowM,lowK,lowDrumMoment,lowDiskMoment,
      EccentricPolya.A,diskMass24,diskEnergy2]
    field_simp [hq.ne']
    ring
  rw [heq]
  exact mul_pos (by positivity) (sub_pos.mpr ht)

private theorem fourthPositive (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (a : Fin 5 → ℝ) (ha : a≠0) :
    0<coefficientForm (lowM d r) (lowK d r) (16/(1-r^2)) a := by
  have h := actualHole d r hr hfit
  have hq : 0<1-r^2 := areaPos h
  have hn : (a 0≠0 ∨ a 1≠0 ∨ a 4≠0) ∨ (a 2≠0 ∨ a 3≠0) := by
    by_contra! hh
    apply ha
    funext i
    fin_cases i
    · exact hh.1.1
    · exact hh.1.2.1
    · exact hh.2.1
    · exact hh.2.2
    · exact hh.1.2.2
  have ht := fiveModeCertificate h (a 0) (a 1) (a 2) (a 3) (a 4) hn
  have heq : coefficientForm (lowM d r) (lowK d r) (16/(1-r^2)) a =
    Real.pi/(6*(1-r^2)) *
      (4*(harmonicMass24 1 0 (a 0) (a 1) (a 2) (a 3) (a 4) -
        harmonicMass24 r d (a 0) (a 1) (a 2) (a 3) (a 4)) -
      3*A r*(harmonicEnergy2 1 0 (a 1) (a 2) (a 3) (a 4) -
        harmonicEnergy2 r d (a 1) (a 2) (a 3) (a 4))) := by
    simp [coefficientForm,Fin.sum_univ_succ,lowM,lowK,lowDrumMoment,lowDiskMoment,
      EccentricPolya.A,harmonicMass24,harmonicEnergy2,diskMass24,diskEnergy2]
    field_simp [hq.ne']
    ring
  rw [heq]
  exact mul_pos (by positivity) (sub_pos.mpr ht)

/-- Actual native index 3, no unproved analytic premises. -/
theorem actualThirdEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 3 < 12 := by
  have hq : 0<1-r^2 := areaPos (actualHole d r hr hfit)
  have hb := polynomialGramEigenvalue d r hr hfit
    (fun i : Fin 4 => lowBasis (Fin.castSucc i)) (12/(1-r^2)) (by positivity)
    (by
      intro a ha
      simp_rw [lowMassExact d r hr.le hfit,lowEnergyExact d r hr.le hfit]
      exact thirdPositive d r hr hfit a ha)
  have hh := (lt_div_iff₀ hq).mp hb
  rwa [mul_comm] at hh

/-- Actual native index 4, no unproved analytic premises. -/
theorem actualFourthEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 4 < 16 := by
  have hq : 0<1-r^2 := areaPos (actualHole d r hr hfit)
  have hb := polynomialGramEigenvalue d r hr hfit lowBasis (16/(1-r^2)) (by positivity)
    (by
      intro a ha
      simp_rw [lowMassExact d r hr.le hfit,lowEnergyExact d r hr.le hfit]
      exact fourthPositive d r hr hfit a ha)
  have hh := (lt_div_iff₀ hq).mp hb
  rwa [mul_comm] at hh

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.actualThirdEigenvalue
#print axioms EccentricPolya.SobolevTransverse.actualFourthEigenvalue
