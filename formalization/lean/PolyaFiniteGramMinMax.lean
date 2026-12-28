import PolyaSmoothLift
import Mathlib.Tactic

/-!
# Finite real trial matrices in the native complex variational principle

The donor uses complex Hilbert spaces. This adapter takes actual Sobolev
vectors with real mass/energy entries and a positive real coefficient
form, complexifies it without an independence assumption, and obtains
strict min–max with the dimension forced by positivity itself.
-/

noncomputable section
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory TopologicalSpace Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya.ComplexNeumann

variable {Ω : Opens (Point 2)} {m : ℕ}

def finiteTrial (u : Fin m → Sobolev Ω) : (Fin m → ℂ) →ₗ[ℂ] Sobolev Ω where
  toFun c := ∑ i, c i • u i
  map_add' a b := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,Finset.smul_sum]

private theorem finiteTrialApply (u : Fin m → Sobolev Ω) (c : Fin m → ℂ) :
    finiteTrial u c = ∑ i, c i • u i := rfl

private theorem massExpansion (u : Fin m → Sobolev Ω) (c : Fin m → ℂ) :
    mass (finiteTrial u c) (finiteTrial u c) =
      ∑ i, ∑ j, conj (c i) * c j * mass (u i) (u j) := by
  simp only [mass,finiteTrialApply,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem energyExpansion (u : Fin m → Sobolev Ω) (c : Fin m → ℂ) :
    energy (finiteTrial u c) (finiteTrial u c) =
      ∑ i, ∑ j, conj (c i) * c j * energy (u i) (u j) := by
  simp only [energy,finiteTrialApply,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right]
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Real coefficient quadratic form, deliberately allowing arbitrary
real mass/energy entries; the actual Hilbert pairings imply symmetry. -/
def coefficientForm (M K : Fin m → Fin m → ℝ) (E : ℝ) (a : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j * (E*M i j-K i j)

private theorem reSum (f : Fin m → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum Complex.reCLM f Finset.univ

private theorem coefficientFormZero (M K : Fin m → Fin m → ℝ) (E : ℝ) :
    coefficientForm M K E 0 = 0 := by simp [coefficientForm]

/-- Exact complexification identity; no independence hypothesis. -/
theorem complexPositiveForm (u : Fin m → Sobolev Ω) (M K : Fin m → Fin m → ℝ)
    (hm : ∀ i j, mass (u i) (u j) = (M i j : ℂ))
    (hk : ∀ i j, energy (u i) (u j) = (K i j : ℂ))
    (E : ℝ) (c : Fin m → ℂ) :
    positiveForm E (finiteTrial u c) =
      coefficientForm M K E (fun i => (c i).re) +
      coefficientForm M K E (fun i => (c i).im) := by
  unfold positiveForm coefficientForm
  rw [massExpansion,energyExpansion]
  simp only [hm,hk,reSum,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  simp only [mul_zero,sub_zero,zero_mul,neg_mul,sub_neg_eq_add]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The full finite complex min–max criterion from positive real matrices.
Positive coefficient form itself forces injection and dimension j+1. -/
theorem finiteGramMinMax {j : ℕ} (u : Fin (j+1) → Sobolev Ω)
    (M K : Fin (j+1) → Fin (j+1) → ℝ) (E : ℝ) (hE : 0<E)
    (hm : ∀ i j, mass (u i) (u j) = (M i j : ℂ))
    (hk : ∀ i j, energy (u i) (u j) = (K i j : ℂ))
    (hpos : ∀ a : Fin (j+1) → ℝ, a ≠ 0 → 0<coefficientForm M K E a) :
    variationalLevel Ω j < ENNReal.ofReal E := by
  have hnonnegative (a : Fin (j+1) → ℝ) : 0≤coefficientForm M K E a := by
    by_cases h : a=0
    · rw [h,coefficientFormZero]
    · exact (hpos a h).le
  have hpositive (c : Fin (j+1) → ℂ) (hc : c ≠ 0) :
      0<positiveForm E (finiteTrial u c) := by
    rw [complexPositiveForm u M K hm hk]
    by_cases hr : (fun i => (c i).re) = (0 : Fin (j+1) → ℝ)
    · have hi : (fun i => (c i).im) ≠ (0 : Fin (j+1) → ℝ) := by
        intro hi
        apply hc
        funext i
        apply Complex.ext
        · exact congrFun hr i
        · exact congrFun hi i
      exact add_pos_of_nonneg_of_pos (hnonnegative _) (hpos _ hi)
    · exact add_pos_of_pos_of_nonneg (hpos _ hr) (hnonnegative _)
  let T := finiteTrial u
  have hker (c : Fin (j+1) → ℂ) (hc : T c=0) : c=0 := by
    by_contra hne
    have hp := hpositive c hne
    change 0<positiveForm E (T c) at hp
    rw [hc] at hp
    simp [positiveForm,mass,energy] at hp
  have hinj : Function.Injective T := by
    intro p q hp
    exact sub_eq_zero.mp (hker (p-q) (by rw [map_sub,hp,sub_self]))
  let S := LinearMap.range T
  let : FiniteDimensional ℂ S := LinearMap.finiteDimensional_range T
  have hdim : Module.finrank ℂ S = j+1 := by
    dsimp [S]
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  apply variationalLevel_lt_of_positive_subspace hE S hdim
  intro v hv
  obtain ⟨c,hc⟩ := v.property
  have hne : c≠0 := by
    intro hz
    apply hv
    apply Subtype.ext
    rw [← hc,hz,map_zero]
    rfl
  change 0<positiveForm E (v : Sobolev Ω)
  rw [← hc]
  exact hpositive c hne

/-- A finite family's actual real polynomial integrals suffice for the
native positive-index min–max bound. No separate weak-derivative or
linear-independence premise remains. -/
theorem polynomialGramMinMax (d r : ℝ) {j : ℕ} (p : Fin (j+1) → PlanePoly)
    (E : ℝ) (hE : 0<E)
    (hpos : ∀ a : Fin (j+1) → ℝ, a≠0 →
      0<coefficientForm
        (fun i j => ∫ x in (domain d r : Set (Point 2)), polynomial (p i) x*polynomial (p j) x)
        (fun i j => ∑ l : Fin 2, ∫ x in (domain d r : Set (Point 2)),
          polynomial (MvPolynomial.pderiv l (p i)) x *
          polynomial (MvPolynomial.pderiv l (p j)) x) E a) :
    variationalLevel (domain d r) j < ENNReal.ofReal E := by
  choose u hu hg using fun i => polynomialLiftExists d r (p i)
  apply finiteGramMinMax u _ _ E hE _ _ hpos
  · intro i j
    exact massOfRepresentatives _ _ _ _ (hu i) (hu j)
  · intro i j
    rw [energyOfRepresentatives _ _ _ _ (hg i) (hg j), ← Complex.ofReal_sum]

/-- The spectral version of the general real polynomial Gram certificate
uses the actual eccentric bounded Lipschitz domain from #222. -/
theorem polynomialGramEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    {j : ℕ} (p : Fin (j+1) → PlanePoly) (E : ℝ) (hE : 0<E)
    (hpos : ∀ a : Fin (j+1) → ℝ, a≠0 →
      0<coefficientForm
        (fun i j => ∫ x in (domain d r : Set (Point 2)), polynomial (p i) x*polynomial (p j) x)
        (fun i j => ∑ l : Fin 2, ∫ x in (domain d r : Set (Point 2)),
          polynomial (MvPolynomial.pderiv l (p i)) x *
          polynomial (MvPolynomial.pderiv l (p j)) x) E a) :
    (admissibleDomain d r hr hfit).mu j < E := by
  have hv := polynomialGramMinMax d r p E hE hpos
  have he := (admissibleDomain d r hr hfit).variationalLevel_eq_mu (by decide) j
  change variationalLevel (domain d r) j =
    ENNReal.ofReal ((admissibleDomain d r hr hfit).mu j) at he
  rw [he] at hv
  exact (ENNReal.ofReal_lt_ofReal_iff hE).mp hv

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.complexPositiveForm
#print axioms EccentricPolya.SobolevTransverse.finiteGramMinMax
#print axioms EccentricPolya.SobolevTransverse.polynomialGramMinMax
#print axioms EccentricPolya.SobolevTransverse.polynomialGramEigenvalue
