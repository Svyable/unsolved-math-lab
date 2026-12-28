import EccentricPolyaMorse
noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000

variable {q : ℝ → ℝ} {s : Scale} {n : ℕ}

def terminal (s : Scale) (E : ℝ) := (solve s zero_le_one (π/2) E).θ 1
def levelCount (s : Scale) (E : ℝ) := ⌈(terminal s E-π/2)/π⌉₊

theorem active (s : Scale) (E : ℝ) (j : ℕ) :
    j < levelCount s E ↔ (j:ℝ)*π+π/2 < terminal s E := by
  rw [levelCount,Nat.lt_ceil,lt_div_iff₀ pi_pos,lt_sub_iff_add_lt]

theorem transverse (fit : Fits s q 0 1) :
    ∃ m : Modes q 0 1 (levelCount s 0) false, ∀ i,
      terminal s (m.E i) = (i.val:ℝ)*π+π/2 := by
  have hits (i : Fin (levelCount s 0)) : ∃ E, E < 0 ∧ terminal s E = (i.val:ℝ)*π+π/2 :=
    shootLevel zero_lt_one le_rfl (le_add_of_nonneg_left (by positivity))
      ((active s 0 i.val).mp i.isLt)
  choose E neg hit using hits
  have inj : Function.Injective E := by
    intro i j eq
    have h := hit i
    rw [eq,hit] at h
    exact Fin.ext (by exact_mod_cast (mul_right_cancel₀ pi_pos.ne' (add_right_cancel h)).symm)
  choose w init slope _ finish using fun i => reconstruct zero_le_one fit
    (solve s zero_le_one (π/2) (E i))
  refine ⟨⟨E,neg,inj,w,fun i => by simp [slope],?_,fun i =>
    ⟨0,left_mem_Icc.mpr zero_le_one,by simp [init]⟩⟩,hit⟩
  intro i
  apply (finish i).mpr
  change cos (terminal s (E i)) = 0
  rw [hit,cos_add_pi_div_two,sin_nat_mul_pi,neg_zero]

theorem levelBound (fit : Fits s q 0 1) (cq : Continuous q) (E : ℝ) :
    (index false (fun t => q t+E) 0 1).toNat ≤ levelCount s E := by
  have h : terminal s E ≤ (levelCount s E:ℝ)*π+π/2 :=
    le_of_not_gt (fun bad => (lt_irrefl _ ((active s E _).mpr bad)))
  have b := shiftedCap zero_lt_one cq fit (solve s zero_le_one (π/2) E) _ h
  simpa using ENat.toNat_le_toNat b (by simp)

theorem layer (fit : Fits s q 0 1) (cq : Continuous q)
    (m : Modes q 0 1 (levelCount s 0) false)
    (hit : ∀ i, terminal s (m.E i) = (i.val:ℝ)*π+π/2)
    (E : ℝ) (neg : E ≤ 0) (g : Fin (levelCount s 0) → ℝ)
    (nn : ∀ i, 0 ≤ g i) (ge : ∀ i, m.E i < E → 1 ≤ g i) :
    (((index false (fun t => q t+E) 0 1).toNat : ℕ) : ℝ) ≤ ∑ i, g i := by
  have mono {u v : ℝ} (le : u ≤ v) : terminal s u ≤ terminal s v :=
    order _ _ le 1 (right_mem_Icc.mpr zero_le_one)
  have le : levelCount s E ≤ levelCount s 0 :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub (mono neg) le_rfl) pi_pos.le)
  let f : Fin (levelCount s E) ↪ Fin (levelCount s 0) := Fin.castLEEmb le
  have sum : ∑ i : Fin (levelCount s E), (1:ℝ) ≤ ∑ i, g i := by
    refine le_trans (b:=∑ i, g (f i)) (Finset.sum_le_sum ?_) ?_
    · intro i _
      apply ge
      by_contra! bad
      have h := mono bad
      rw [hit] at h
      exact ((active s E i.val).mp i.isLt).not_ge h
    · rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => nn i)
  simp at sum
  exact (Nat.cast_le.mpr (levelBound fit cq E)).trans sum

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.layer
