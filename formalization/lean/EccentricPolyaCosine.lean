import EccentricPolyaSlice
noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000

theorem cosineFamily {Y : ℝ} (_yp : 0 < Y) :
    ∃ m : Modes (fun _ => Y^2) 0 1 ⌈Y/π⌉₊ false, ∀ i, m.E i = π^2*(i.val:ℝ)^2-Y^2 := by
  let n := ⌈Y/π⌉₊
  let k (i : Fin n) := i.val*π
  let E (i : Fin n) := π^2*(i.val:ℝ)^2-Y^2
  have w (i : Fin n) : ∃ w : Wave (fun _ => Y^2) 0 1 (E i),
      w.v 0 = 0 ∧ w.v 1 = 0 ∧ w.u 0 ≠ 0 := by
    refine ⟨⟨fun t => cos (k i*t),fun t => -sin (k i*t)*k i,?_,?_⟩,?_,?_,?_⟩
    · intro t _
      simpa using ((hasDerivAt_id' t).const_mul (k i)).cos
    · intro t _
      convert (((hasDerivAt_id' t).const_mul (k i)).sin.neg.mul_const (k i)) using 1
      all_goals first | rfl | unfold E k; ring
    · simp
    · simp [k,sin_nat_mul_pi]
    · simp
  choose u l r live using w
  refine ⟨⟨E,?_,?_,u,l,r,fun i => ⟨0,left_mem_Icc.mpr zero_le_one,live i⟩⟩,fun _ => rfl⟩
  · intro i
    have h := (lt_div_iff₀ pi_pos).mp (Nat.lt_ceil.mp i.isLt)
    unfold E
    linarith only [pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)]
  · intro i j eq
    unfold E at eq
    have h := mul_left_cancel₀ (sq_pos_of_pos pi_pos).ne' (sub_left_inj.mp eq)
    exact Fin.ext (by exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp h)

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.cosineFamily
