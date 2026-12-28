import PolyaDegreeTenMoments
import EccentricPolya

/-!
# Reusable exact normalized sparse Gram budget

An archived matrix of the scaled form 30(4k mass−(1−r²) energy),
with integrals normalized by π, is sufficient for the actual operator
inequality. Degree-valid lists make coefficient checks finite and exact.
-/
noncomputable section
set_option maxHeartbeats 5000000
open Set MeasureTheory
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya

def validTerms (n : ℕ) (T : List TrialTerm) : Prop :=
  ∀ t∈T, t.xdeg+t.ydeg≤n

private theorem productValid (n m : ℕ) (A B : List TrialTerm)
    (ha : validTerms n A) (hb : validTerms m B) :
    validTerms (n+m) (termsMul A B) := by
  intro t ht
  rcases List.mem_flatMap.mp ht with ⟨a,ha',hm⟩
  rcases List.mem_map.mp hm with ⟨b,hb',rfl⟩
  have h1 := ha a ha'
  have h2 := hb b hb'
  change (a.xdeg+b.xdeg)+(a.ydeg+b.ydeg)≤n+m
  omega

private theorem partialValid (n : ℕ) (A : List TrialTerm) (l : Fin 2)
    (ha : validTerms n A) : validTerms n (termsPartial l A) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨a,ha',rfl⟩
  have h1 := ha a ha'
  by_cases hl : l=0
  · simp [termPartial,hl]; omega
  · simp [termPartial,hl]; omega

def sparseBudget (d r k : ℝ) (A B : List TrialTerm) : ℝ :=
  30*(4*k*termsNormalized d r (termsMul A B) -
    (1-r^2)*(∑ l : Fin 2, termsNormalized d r (termsMul (termsPartial l A) (termsPartial l B))))

def degreeTenBudget (d r k : ℝ) (A B : List TrialTerm) : ℝ :=
  30*(4*k*degreeTenTerms d r (termsMul A B) -
    (1-r^2)*(∑ l : Fin 2, degreeTenTerms d r (termsMul (termsPartial l A) (termsPartial l B))))

/-- Every product and derivative product in a degree-five trial basis
can use the checked degree-ten exact moment table. -/
theorem sparseBudgetDegreeTen (d r k : ℝ) (A B : List TrialTerm)
    (ha : validTerms 5 A) (hb : validTerms 5 B) :
    sparseBudget d r k A B=degreeTenBudget d r k A B := by
  unfold sparseBudget degreeTenBudget
  rw [termsDegreeTenExact d r _ (productValid 5 5 A B ha hb)]
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  exact termsDegreeTenExact d r _ (productValid 5 5 _ _ (partialValid 5 A l ha) (partialValid 5 B l hb))

/-- Exact normalized list-budget certificate in the native spectral model.
The only mathematical inputs are the actual list-entry equalities and
positive arithmetic coefficient form. -/
theorem sparseBudgetEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (j : ℕ) (hj : 0<j) (p : Fin (j+1) → List TrialTerm)
    (B : Fin (j+1) → Fin (j+1) → ℝ)
    (hB : ∀ i l, sparseBudget d r j (p i) (p l)=B i l)
    (hpos : ∀ a : Fin (j+1) → ℝ, a≠0 →
      0<∑ i, ∑ l, a i*a l*B i l) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu j < 4*(j:ℝ) := by
  have hr1 : r<1 := by linarith [abs_nonneg d]
  have hq : 0<1-r^2 := by nlinarith
  let E := 4*(j:ℝ)/(1-r^2)
  have hE : 0<E := by dsimp [E]; positivity
  have hscale : 0<Real.pi/(30*(1-r^2)) := by positivity
  have hv := polynomialGramEigenvalue d r hr hfit (fun i => termsPoly (p i)) E hE
    (by
      intro a ha
      unfold coefficientForm
      simp_rw [termsMass d r hr.le hfit,termsEnergy d r hr.le hfit]
      have he (i l : Fin (j+1)) :
        E*(Real.pi*termsNormalized d r (termsMul (p i) (p l))) -
          Real.pi*(∑ t : Fin 2, termsNormalized d r
            (termsMul (termsPartial t (p i)) (termsPartial t (p l)))) =
          (Real.pi/(30*(1-r^2)))*B i l := by
        rw [← hB i l]
        unfold sparseBudget
        dsimp [E]
        field_simp [hq.ne']
        ring
      simp_rw [he]
      have hh : (∑ i, ∑ l, a i*a l*(Real.pi/(30*(1-r^2))*B i l)) =
        (Real.pi/(30*(1-r^2)))*(∑ i,∑ l, a i*a l*B i l) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [hh]
      exact mul_pos hscale (hpos a ha))
  have h := (lt_div_iff₀ hq).mp hv
  rwa [mul_comm] at h

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.sparseBudgetDegreeTen
#print axioms EccentricPolya.SobolevTransverse.sparseBudgetEigenvalue
