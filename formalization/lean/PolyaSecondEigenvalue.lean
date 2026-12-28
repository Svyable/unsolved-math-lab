import PolyaLongitudinalMoments
import PolyaFiniteGramMinMax

/-!
# Actual second spectral index by affine functions

Using the full longitudinal/transverse moments, complete the square in
the affine mass form. Eccentricity only changes the longitudinal variance;
the clearance constraint controls the loss uniformly.
-/
noncomputable section
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory TopologicalSpace Complex
open scoped ENNReal InnerProductSpace Distributions
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya
open HighDimensionalNeumannPolya.ComplexNeumann

private def affineFamily (i : Fin 3) (x : Point 2) : ℝ :=
  if i=0 then 1 else if i=1 then x 0 else x 1

private theorem familyZero : affineFamily 0 = (fun _ : Point 2 => (1:ℝ)) := by
  funext x
  simp [affineFamily]

private theorem familyOne : affineFamily 1 =
    ((EuclideanSpace.proj (0:Fin 2) : Point 2 →L[ℝ] ℝ) : Point 2 → ℝ) := by
  funext x
  simp [affineFamily,EuclideanSpace.proj]

private theorem familyTwo : affineFamily 2 =
    ((EuclideanSpace.proj (1:Fin 2) : Point 2 →L[ℝ] ℝ) : Point 2 → ℝ) := by
  funext x
  simp [affineFamily,EuclideanSpace.proj]

private theorem affineSmooth (i : Fin 3) : ContDiff ℝ 1 (affineFamily i) := by
  by_cases h0 : i=0
  · subst i
    rw [familyZero]; exact contDiff_const
  · by_cases h1 : i=1
    · subst i
      rw [familyOne]; exact (EuclideanSpace.proj (0:Fin 2) : Point 2 →L[ℝ] ℝ).contDiff
    · have h2 : i=2 := by omega
      subst i
      rw [familyTwo]; exact (EuclideanSpace.proj (1:Fin 2) : Point 2 →L[ℝ] ℝ).contDiff

private def affineGradient (i : Fin 3) (l : Fin 2) : ℝ :=
  if i=0 then 0 else if i=1 then (if l=0 then 1 else 0) else if l=1 then 1 else 0

private theorem affineDerivative (i : Fin 3) (x : Point 2) (l : Fin 2) :
    fderiv ℝ (affineFamily i) x (EuclideanSpace.single l 1) = affineGradient i l := by
  by_cases h0 : i=0
  · subst i
    rw [familyZero]; simp [affineGradient]
  · by_cases h1 : i=1
    · subst i
      rw [familyOne,((EuclideanSpace.proj (0:Fin 2) : Point 2 →L[ℝ] ℝ).hasFDerivAt (x:=x)).fderiv]
      simp [affineGradient,EuclideanSpace.proj,eq_comm]
    · have h2 : i=2 := by omega
      subst i
      rw [familyTwo,((EuclideanSpace.proj (1:Fin 2) : Point 2 →L[ℝ] ℝ).hasFDerivAt (x:=x)).fderiv]
      simp [affineGradient,EuclideanSpace.proj,eq_comm]

private def affineM (d r : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![Real.pi*(1-r^2),-Real.pi*d*r^2,0],
    ![-Real.pi*d*r^2,Real.pi*((1-r^4)/4-d^2*r^2),0],
    ![0,0,Real.pi*(1-r^4)/4]]

private def affineK (r : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0,0,0],![0,Real.pi*(1-r^2),0],![0,0,Real.pi*(1-r^2)]]

private theorem affineMassActual (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) (i j : Fin 3) :
    (∫ x in (domain d r : Set (Point 2)), affineFamily i x*affineFamily j x) = affineM d r i j := by
  obtain ⟨ha,hy,hyy⟩ := physicalIntegrals d r hr hfit
  obtain ⟨hx,hxx,hxy⟩ := physicalLongitudinal d r hr hfit
  fin_cases i <;> fin_cases j <;>
    simp [affineFamily,affineM,← pow_two,mul_comm,ha,hx,hy,hxx,hyy,hxy]

private theorem affineEnergyActual (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) (i j : Fin 3) :
    (∑ l : Fin 2, ∫ _ in (domain d r : Set (Point 2)), affineGradient i l*affineGradient j l) =
      affineK r i j := by
  have ha := (physicalIntegrals d r hr hfit).1
  simp at ha
  fin_cases i <;> fin_cases j <;> simp [affineK,affineGradient,ha]

/-- The clearance-only inequality controlling the longitudinal mass loss. -/
theorem affineClearance (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    4*r*d^2 ≤ (1-r^2)^2 := by
  have hr1 : r<1 := by linarith [abs_nonneg d]
  have hd : d^2≤(1-r)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr (by linarith)
  calc
    4*r*d^2 ≤ 4*r*(1-r)^2 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (1+r)^2*(1-r)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (r-1)]) (sq_nonneg _)
    _ = _ := by ring

/-- The full real affine form at the second strict Pólya threshold. -/
theorem affinePositive (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (a : Fin 3 → ℝ) (ha : a≠0) :
    0<coefficientForm (affineM d r) (affineK r) (8/(1-r^2)) a := by
  let V := Real.pi*(1-r^2)
  let B := -Real.pi*d*r^2
  let W := Real.pi*((1-r^4)/4-d^2*r^2)
  let Y := Real.pi*(1-r^4)/4
  let E := 8/(1-r^2)
  have hr1 : r<1 := by linarith [abs_nonneg d]
  have hq : 0<1-r^2 := by nlinarith
  have hV : 0<V := by dsimp [V]; positivity
  have hE : 0<E := by dsimp [E]; positivity
  have hC : 0<1+3*r^2-2*r := by nlinarith [sq_nonneg (r-1),sq_pos_of_pos hr]
  have hcharge : 8*d^2*r^2/(1-r^2)^2 ≤ 2*r := by
    apply (div_le_iff₀ (sq_pos_of_pos hq)).mpr
    have h := mul_le_mul_of_nonneg_left (affineClearance d r hr hfit) (show 0≤2*r by positivity)
    nlinarith
  have hX : E*(W-B^2/V)-V =
      Real.pi*(1+3*r^2-8*d^2*r^2/(1-r^2)^2) := by
    dsimp [E,W,B,V]
    field_simp [Real.pi_ne_zero,hq.ne']
    ring
  have hXpos : 0<E*(W-B^2/V)-V := by
    rw [hX]
    exact mul_pos Real.pi_pos (by linarith)
  have hY : E*Y-V = Real.pi*(1+3*r^2) := by
    dsimp [E,Y,V]
    field_simp [hq.ne']
    ring
  have hYpos : 0<E*Y-V := by rw [hY]; positivity
  have hex : coefficientForm (affineM d r) (affineK r) E a =
      E*V*(a 0+B/V*a 1)^2 + (E*(W-B^2/V)-V)*(a 1)^2 + (E*Y-V)*(a 2)^2 := by
    unfold coefficientForm
    simp only [Fin.sum_univ_three]
    simp [affineM,affineK]
    dsimp [E,V,B,W,Y] at *
    field_simp [Real.pi_ne_zero,hq.ne']
    ring
  change 0<coefficientForm (affineM d r) (affineK r) E a
  rw [hex]
  by_cases h1 : a 1=0
  · by_cases h2 : a 2=0
    · have h0 : a 0≠0 := by
        intro h
        apply ha
        funext i
        fin_cases i <;> assumption
      rw [h1,h2]
      simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0)]
      exact mul_pos (mul_pos hE hV) (sq_pos_of_ne_zero h0)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (mul_nonneg hE.le hV.le) (sq_nonneg _))
        (mul_nonneg hXpos.le (sq_nonneg _))) (mul_pos hYpos (sq_pos_of_ne_zero h2))
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hE.le hV.le) (sq_nonneg _))
        (mul_pos hXpos (sq_pos_of_ne_zero h1))) (mul_nonneg hYpos.le (sq_nonneg _))

/-- Actual native Pólya inequality at k=2, all strict-clearance eccentricities. -/
theorem actualSecondEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 2 < 8 := by
  choose u hu hg using fun i => smoothLiftExists d r (affineFamily i) (affineSmooth i)
  have hgrad (i : Fin 3) (l : Fin 2) :
      ∀ᵐ x ∂(volume.restrict (domain d r : Set (Point 2))),
      gradient (domain d r) (u i) l x = (affineGradient i l : ℂ) := by
    filter_upwards [hg i l] with x hx
    rwa [affineDerivative] at hx
  have hm (i j : Fin 3) : mass (u i) (u j) = (affineM d r i j : ℂ) := by
    rw [massOfRepresentatives _ _ _ _ (hu i) (hu j),affineMassActual d r hr hfit]
  have hk (i j : Fin 3) : energy (u i) (u j) = (affineK r i j : ℂ) := by
    rw [energyOfRepresentatives _ _ _ _ (hgrad i) (hgrad j),← Complex.ofReal_sum,
      affineEnergyActual d r hr hfit]
  have hq : 0<1-r^2 := by nlinarith [show r<1 by linarith [abs_nonneg d]]
  have hE : 0<8/(1-r^2) := by positivity
  have hv := finiteGramMinMax u (affineM d r) (affineK r) _ hE hm hk
    (affinePositive d r hr hfit)
  have he := (admissibleDomain d r hr hfit).variationalLevel_eq_mu (by decide) 2
  change variationalLevel (domain d r) 2 =
    ENNReal.ofReal ((admissibleDomain d r hr hfit).mu 2) at he
  rw [he] at hv
  have hb := (ENNReal.ofReal_lt_ofReal_iff hE).mp hv
  have h := (lt_div_iff₀ hq).mp hb
  rwa [mul_comm] at h

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.affineClearance
#print axioms EccentricPolya.SobolevTransverse.affinePositive
#print axioms EccentricPolya.SobolevTransverse.actualSecondEigenvalue
