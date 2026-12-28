import EccentricPolyaDiskInertia
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}


abbrev Sectors (x : ℝ) := Unit ⊕ Fin 2 × Fin ⌈x⌉₊
def order (x : ℝ) : Sectors x → ℕ
  | .inl _ => 0
  | .inr j => j.2.val+1

theorem sumModes (x : ℝ) : ∑ i, modes (order x i) x = count x := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [order,Fintype.card_unit,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  unfold count
  rw [Fin.sum_univ_eq_sum_range (fun j => modes (j+1) x)]

theorem attained (m : ℕ) (x : ℝ) : Space m x (modes m x) := by
  apply Nat.sSup_mem _ (bounded m x)
  refine ⟨0,fun _ _ => 0,fun _ _ => 0,fun z => ?_⟩
  refine ⟨⟨fun a _ _ => ?_,?_,?_⟩,?_,fun nz => (nz (Subsingleton.elim _ _)).elim⟩
  · rw [show mix z (fun _ _ => 0) = fun _ => 0 by funext; simp [mix]]; simp [Sobolev,continuousOn_const,intervalIntegrable_const]
  · simp [mix,intervalIntegrable_const]
  · simp [mix,intervalIntegrable_const]
  · unfold angular
    simp [mix,intervalIntegrable_const]

abbrev Coeff (x : ℝ) := ∀ i : Sectors x, Fin (modes (order x i) x) → ℝ

theorem dimCoeff (x : ℝ) : Module.finrank ℝ (Coeff x) = count x := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fin_fun,sumModes]

def synth {E : Type} [AddCommGroup E] [Module ℝ E] (P : E →ₗ[ℝ] Fin n → ℝ)
    (U : Fin n → ℝ → ℝ) : E →ₗ[ℝ] ℝ → ℝ where
  toFun z := mix (P z) U
  map_add' := by intros; funext; simp [mix,add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; funext; simp [mix,Finset.mul_sum,mul_assoc]

/-- Attain the entire strict count simultaneously with independent
radial columns for the two copies of every positive order. -/
theorem fullSpace (x : ℝ) :
    ∃ f : ∀ i, Channel (Coeff x) (order x i),
      ∀ z : Coeff x, z ≠ 0 → ∑ i, (f i).q x z < 0 := by
  classical
  choose U V h using fun i : Sectors x => attained (order x i) x
  let f : ∀ i, Channel (Coeff x) (order x i) := fun i =>
    ⟨synth (LinearMap.proj i) (U i),synth (LinearMap.proj i) (V i),
      fun z => ⟨(h i (z i)).1,(h i (z i)).2.1⟩⟩
  refine ⟨f,fun z nz => ?_⟩
  obtain ⟨j,ne⟩ := Function.ne_iff.mp nz
  refine Finset.sum_neg' (fun i _ => ?_) ⟨j,Finset.mem_univ _,(h j (z j)).2.2 ne⟩
  by_cases e : z i = 0
  · change action _ x (mix (z i) (U i)) (mix (z i) (V i)) ≤ 0
    simp [action,angular,mix,e]
  exact ((h i (z i)).2.2 e).le

theorem noLarger {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : ∀ i, Channel E (order x i)) (neg : ∀ z : E, z ≠ 0 → ∑ i, (f i).q x z < 0) :
    Module.finrank ℝ E ≤ count x := by
  obtain ⟨J,inst,P,h,w⟩ := joint (order x) f x
  rw [sumModes] at h
  by_contra! big
  obtain ⟨z,nz,k⟩ := Analytic.escape P (by rw [Module.finrank_pi]; exact h.trans_lt big)
  exact (neg z nz).not_ge (w z k)

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.fullSpace
#print axioms EccentricPolya.Disk.noLarger
