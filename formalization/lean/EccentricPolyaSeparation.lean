import EccentricPolyaProducts
import EccentricPolyaCosine
noncomputable section
namespace EccentricPolya.Box
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 2400000

variable {a L A B X e : ℝ} {n : ℕ} {q : ℝ → ℝ}

theorem longitudinal (a : ℝ) (lp : 0 < L) (A B : ℝ) :
    ∃ k : ℕ, Negative true (fun x => (A-B*a)+B*x) a (a+L) k ∧
      (∫ y in (0:ℝ)..L, √(A+B*y)) ≤ π*k+π := by
  let r := (∫ y in (0:ℝ)..L, √(A+B*y))/π
  let k := ⌈r⌉₊-1
  refine ⟨k,?_,?_⟩
  · by_cases h : k = 0
    · rw [h]
      refine ⟨0,0,fun z => ?_⟩
      have eq : z = 0 := Subsingleton.elim _ _
      have mz : mix z (0 : Fin 0 → ℝ → ℝ) = (fun _ => 0) := by funext; simp [mix]
      rw [mz]; simp [Sobolev,eq,continuousOn_const,intervalIntegrable_const]
    have lt : k < ⌈r⌉₊ := by unfold k at *; omega
    apply trialSpace (by linarith)
    rw [show (fun x => √(A-B*a+B*x)) = (fun x => (fun y => √(A+B*y)) (x-a)) by
      funext x; dsimp; ring_nf, integral_comp_sub_right (fun y => √(A+B*y)) a,sub_self,add_sub_cancel_left]
    exact (lt_div_iff₀ pi_pos).mp (Nat.lt_ceil.mp lt)
  · have h : r ≤ (k:ℝ)+1 := by
      refine (Nat.le_ceil r).trans ?_
      exact_mod_cast (show ⌈r⌉₊ ≤ k+1 by unfold k; omega)
    linarith only [(div_le_iff₀ pi_pos).mp h]

theorem separation (a : ℝ) (lp : 0 < L) (cq : Continuous q) (m : Modes q 0 1 n false)
    (A B : ℝ) :
    ∃ N : ℕ, HasSpace a (a+L) (fun x t => q t+(A+B*(x-a))) N ∧
      (∑ i, ∫ y in (0:ℝ)..L, √((A-m.E i)+B*y)) ≤ π*N+π*n := by
  choose k tr hi using fun i => longitudinal a lp (A-m.E i) B
  refine ⟨∑ i, k i,?_,?_⟩
  · rw [show (fun x t => q t+(A+B*(x-a))) = (fun x t => q t+(A-B*a+B*x)) by funext; ring]
    apply separated (by linarith) cq m
    intro i
    rw [show A-B*a-m.E i = A-m.E i-B*a by ring]
    exact tr i
  · refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)).trans ?_
    simp [Finset.sum_add_distrib,← Finset.mul_sum,mul_comm]

end EccentricPolya.Box
#print axioms EccentricPolya.Box.separation
