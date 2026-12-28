import PolyaSparseTrialCompiler

/-!
# Degree-ten exact normalized real moment table
The closed polynomial coefficients are generated from translated centered
moments, then checked against the kernel-certified arbitrary-degree
binomial evaluator. The generator is not part of the trusted base.
-/
noncomputable section
set_option maxHeartbeats 120000000
open Set MeasureTheory
namespace EccentricPolya.SobolevTransverse

def degreeTenMoment (d r : ℝ) : ℕ → ℕ → ℝ
  | 0,0 => r^2
  | 0,2 => (1/4:ℝ)*r^4
  | 0,4 => (1/8:ℝ)*r^6
  | 0,6 => (5/64:ℝ)*r^8
  | 0,8 => (7/128:ℝ)*r^10
  | 0,10 => (21/512:ℝ)*r^12
  | 1,0 => d*r^2
  | 1,2 => (1/4:ℝ)*d*r^4
  | 1,4 => (1/8:ℝ)*d*r^6
  | 1,6 => (5/64:ℝ)*d*r^8
  | 1,8 => (7/128:ℝ)*d*r^10
  | 2,0 => d^2*r^2 + (1/4:ℝ)*r^4
  | 2,2 => (1/4:ℝ)*d^2*r^4 + (1/24:ℝ)*r^6
  | 2,4 => (1/8:ℝ)*d^2*r^6 + (1/64:ℝ)*r^8
  | 2,6 => (5/64:ℝ)*d^2*r^8 + (1/128:ℝ)*r^10
  | 2,8 => (7/128:ℝ)*d^2*r^10 + (7/1536:ℝ)*r^12
  | 3,0 => d^3*r^2 + (3/4:ℝ)*d*r^4
  | 3,2 => (1/4:ℝ)*d^3*r^4 + (1/8:ℝ)*d*r^6
  | 3,4 => (1/8:ℝ)*d^3*r^6 + (3/64:ℝ)*d*r^8
  | 3,6 => (5/64:ℝ)*d^3*r^8 + (3/128:ℝ)*d*r^10
  | 4,0 => d^4*r^2 + (3/2:ℝ)*d^2*r^4 + (1/8:ℝ)*r^6
  | 4,2 => (1/4:ℝ)*d^4*r^4 + (1/4:ℝ)*d^2*r^6 + (1/64:ℝ)*r^8
  | 4,4 => (1/8:ℝ)*d^4*r^6 + (3/32:ℝ)*d^2*r^8 + (3/640:ℝ)*r^10
  | 4,6 => (5/64:ℝ)*d^4*r^8 + (3/64:ℝ)*d^2*r^10 + (1/512:ℝ)*r^12
  | 5,0 => d^5*r^2 + (5/2:ℝ)*d^3*r^4 + (5/8:ℝ)*d*r^6
  | 5,2 => (1/4:ℝ)*d^5*r^4 + (5/12:ℝ)*d^3*r^6 + (5/64:ℝ)*d*r^8
  | 5,4 => (1/8:ℝ)*d^5*r^6 + (5/32:ℝ)*d^3*r^8 + (3/128:ℝ)*d*r^10
  | 6,0 => d^6*r^2 + (15/4:ℝ)*d^4*r^4 + (15/8:ℝ)*d^2*r^6 + (5/64:ℝ)*r^8
  | 6,2 => (1/4:ℝ)*d^6*r^4 + (5/8:ℝ)*d^4*r^6 + (15/64:ℝ)*d^2*r^8 + (1/128:ℝ)*r^10
  | 6,4 => (1/8:ℝ)*d^6*r^6 + (15/64:ℝ)*d^4*r^8 + (9/128:ℝ)*d^2*r^10 + (1/512:ℝ)*r^12
  | 7,0 => d^7*r^2 + (21/4:ℝ)*d^5*r^4 + (35/8:ℝ)*d^3*r^6 + (35/64:ℝ)*d*r^8
  | 7,2 => (1/4:ℝ)*d^7*r^4 + (7/8:ℝ)*d^5*r^6 + (35/64:ℝ)*d^3*r^8 + (7/128:ℝ)*d*r^10
  | 8,0 => d^8*r^2 + 7*d^6*r^4 + (35/4:ℝ)*d^4*r^6 + (35/16:ℝ)*d^2*r^8 + (7/128:ℝ)*r^10
  | 8,2 => (1/4:ℝ)*d^8*r^4 + (7/6:ℝ)*d^6*r^6 + (35/32:ℝ)*d^4*r^8 + (7/32:ℝ)*d^2*r^10 + (7/1536:ℝ)*r^12
  | 9,0 => d^9*r^2 + 9*d^7*r^4 + (63/4:ℝ)*d^5*r^6 + (105/16:ℝ)*d^3*r^8 + (63/128:ℝ)*d*r^10
  | 10,0 => d^10*r^2 + (45/4:ℝ)*d^8*r^4 + (105/4:ℝ)*d^6*r^6 + (525/32:ℝ)*d^4*r^8 + (315/128:ℝ)*d^2*r^10 + (21/512:ℝ)*r^12
  | _,_ => 0

/-- Complete physical moment table through total degree ten, exact for
all real centers and radii at the algebraic evaluator. -/
theorem degreeTenExact (d r : ℝ) (i j : ℕ) (h : i+j≤10) :
    normalizedRealMoment d r i j = degreeTenMoment d r i j := by
  have hi : i≤10 := by omega
  have hj : j≤10 := by omega
  interval_cases i <;> interval_cases j
  all_goals try omega
  all_goals norm_num [normalizedRealMoment,realPhase,degreeTenMoment]
  all_goals
    norm_num [realBinomialCoeff,realComplexMoment,Finset.sum_range_succ,Nat.choose]
  all_goals ring

/-- Table evaluation of a sparse polynomial. -/
def degreeTenTerms (d r : ℝ) (T : List TrialTerm) : ℝ :=
  (T.map fun t => (t.coeff:ℝ)*
      (degreeTenMoment 0 1 t.xdeg t.ydeg-degreeTenMoment d r t.xdeg t.ydeg)).sum

theorem termsDegreeTenExact (d r : ℝ) (T : List TrialTerm)
    (h : ∀ t∈T, t.xdeg+t.ydeg≤10) :
    termsNormalized d r T = degreeTenTerms d r T := by
  induction T with
  | nil => rfl
  | cons t T ih =>
      have ht := h t (by simp)
      have hT : ∀ u∈T, u.xdeg+u.ydeg≤10 := fun u hu => h u (by simp [hu])
      change termNormalized d r t+termsNormalized d r T =
        (t.coeff:ℝ)*(degreeTenMoment 0 1 t.xdeg t.ydeg-degreeTenMoment d r t.xdeg t.ydeg)+degreeTenTerms d r T
      rw [ih hT,termNormalized,degreeTenExact 0 1 _ _ ht,degreeTenExact d r _ _ ht]

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.degreeTenExact
#print axioms EccentricPolya.SobolevTransverse.termsDegreeTenExact
