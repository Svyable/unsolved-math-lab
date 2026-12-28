import EccentricPolyaDiskPair
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

variable {E : Type} [AddCommGroup E] [Module ℝ E]

namespace Channel
variable (f : Channel E m)

def contains (x : ℝ) (n : ℕ) : Prop :=
  ∃ W : Fin n → E, ∀ z : Fin n → ℝ, z ≠ 0 → f.q x (∑ i, z i • W i) < 0

theorem capacity (h : f.contains x n) : n ≤ modes m x := by
  apply le_csSup (bounded m x)
  obtain ⟨W,w⟩ := h
  refine ⟨fun i => f.U (W i),fun i => f.V (W i),fun z => ?_⟩
  have e (F : E →ₗ[ℝ] ℝ → ℝ) : mix z (fun i => F (W i)) = F (∑ i, z i • W i) := by
    funext t
    simp [mix,map_sum,Finset.sum_apply]
  rw [e f.U,e f.V]
  exact ⟨(f.good _).1,(f.good _).2,w z⟩

theorem annihilator (x : ℝ) :
    ∃ d : ℕ, d ≤ modes m x ∧ ∃ P : E →ₗ[ℝ] (Fin d → ℝ),
      ∀ z, P z = 0 → 0 ≤ f.q x z := by
  classical
  let S := {n | f.contains x n}
  have ne : S.Nonempty := by
    refine ⟨0,fun _ => 0,fun z nz => ?_⟩
    exact (nz (Subsingleton.elim _ _)).elim
  have bd : BddAbove S := ⟨modes m x,fun _ h => f.capacity h⟩
  let d := sSup S
  have h : f.contains x d := Nat.sSup_mem ne bd
  refine ⟨d,f.capacity h,?_⟩
  obtain ⟨W,w⟩ := h
  refine ⟨LinearMap.pi (fun i => f.pair x (W i)),fun z hz => ?_⟩
  by_contra! neg
  have big : f.contains x (d+1) := by
    refine ⟨Fin.cons z W,?_⟩
    intro t nz
    let u : Fin d → ℝ := fun i => t i.succ
    have ortho : f.pair x (∑ i, u i • W i) z = 0 := by
      rw [f.symm,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul,f.symm,show f.pair x (W i) z = 0 from congrFun hz i,smul_zero]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [f.split _ _ _ ortho]
    by_cases zu : u = 0
    · have tn : t 0 ≠ 0 := by
        intro e
        apply nz
        funext i
        exact Fin.cases e (fun j => congrFun zu j) i
      rw [zu]
      have q0 : f.q x 0 = 0 := by rw [← f.diag,map_zero]
      simpa [q0] using mul_neg_of_pos_of_neg (sq_pos_of_ne_zero tn) neg
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) neg.le) (w u zu)
  exact Nat.not_succ_le_self d (le_csSup bd big)
end Channel

/-- The same coefficient vector may feed every angular sector. -/
theorem joint {ι : Type} [Fintype ι] (order : ι → ℕ) (f : ∀ i, Channel E (order i))
    (x : ℝ) : ∃ (J : Type) (_ : Fintype J) (P : E →ₗ[ℝ] (J → ℝ)),
      Fintype.card J ≤ ∑ i, modes (order i) x ∧
      ∀ z, P z = 0 → 0 ≤ ∑ i, (f i).q x z := by
  classical
  choose d h using fun i => (f i).annihilator x
  choose P p using fun i => (h i).2
  refine ⟨Σ i, Fin (d i),inferInstance,LinearMap.pi (fun j =>
    (LinearMap.proj j.2).comp (P j.1)),?_,?_⟩
  · simp only [Fintype.card_sigma,Fintype.card_fin]
    exact Finset.sum_le_sum (fun i _ => (h i).1)
  · intro z hz
    exact Finset.sum_nonneg (fun i _ => p i z (by funext j; exact congrFun hz ⟨i,j⟩))

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.Channel.annihilator
#print axioms EccentricPolya.Disk.joint
