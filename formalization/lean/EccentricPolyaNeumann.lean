import EccentricPolyaWave

noncomputable section
namespace EccentricPolya.Shoot
open Real Set
set_option maxHeartbeats 1200000
variable {s : Scale} {q : ℝ → ℝ} {a b E F x : ℝ}

/-- Physical strict classical Neumann spectrum. A state is nontrivial on the
interval itself, independent of how its components extend past the ends. -/
def negativeN (q : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {E | E < 0 ∧ ∃ w : Wave q a b E, w.v a = 0 ∧ w.v b = 0 ∧
    ∃ t ∈ Icc a b, w.u t ≠ 0}

theorem shootLevel (ab : a < b) (base : x ≤ π/2) {L : ℝ}
    (lo : π/2 ≤ L) (hi : L < (solve s ab.le x 0).θ b) :
    ∃ E : ℝ, E < 0 ∧ (solve s ab.le x E).θ b = L := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((s.cp.pow 2).continuousOn (s := Icc a b))
  have low : ∀ t ∈ Icc a b, s.p t^2 + (-|C|-1) < 0 := by
    intro t ht
    have v := h t ht
    change ‖s.p t ^ 2‖ ≤ C at v
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (s.p t))] at v
    linarith [le_abs_self C]
  have l := below (solve s ab.le x (-|C|-1)) ab base low
  obtain ⟨E,hE,eq⟩ := intermediate_value_Icc (show -|C|-1 ≤ 0 by linarith [abs_nonneg C])
    (terminalContinuous s ab.le x).continuousOn (show L ∈ Icc _ _ from ⟨l.le.trans lo,hi.le⟩)
  exact ⟨E,hE.2.lt_of_ne (fun e => by subst E; exact hi.ne eq.symm),eq⟩

theorem simpleN (fit : Fits s q a b) (w : Wave q a b E) (h : w.v a = 0)
    (z : Shot s a b (π/2) E) (ab : a ≤ b) :
    ∃ u : Wave q a b E, u.u a = 1 ∧ u.v a = 0 ∧
      (u.v b = 0 ↔ cos (z.θ b) = 0) ∧
      ∀ t ∈ Icc a b, w.u t = w.u a*u.u t ∧ w.v t = w.u a*u.v t := by
  obtain ⟨u,i,j,_,k⟩ := reconstruct ab fit z
  simp only [sin_pi_div_two,cos_pi_div_two,mul_zero] at i j
  exact ⟨u,i,j,k,proportional w u fit.cont _ (by rw [i,mul_one]) (by rw [j,h,mul_zero])⟩

theorem eigen_iff (fit : Fits s q a b) (ab : a ≤ b) (z : Shot s a b (π/2) E) :
    E ∈ negativeN q a b ↔ E < 0 ∧ cos (z.θ b) = 0 := by
  constructor
  · rintro ⟨neg,w,h,g,t,ht,nt⟩
    obtain ⟨u,_,_,k,m⟩ := simpleN fit w h z ab
    refine ⟨neg,k.mp ?_⟩
    have wa : w.u a ≠ 0 := by
      intro e
      exact nt (by rw [(m t ht).1,e,zero_mul])
    exact (mul_eq_zero.mp ((m b (right_mem_Icc.mpr ab)).2.symm.trans g)).resolve_left wa
  · rintro ⟨neg,hit⟩
    obtain ⟨w,i,j,_,k⟩ := reconstruct ab fit z
    exact ⟨neg,w,by simp [j],k.mpr hit,a,left_mem_Icc.mpr ab,by simp [i]⟩

theorem level {t : ℝ} (ht : 0 ≤ t) (hit : cos t = 0) :
    ∃ j : ℕ, t = (j:ℝ)*π + π/2 := by
  obtain ⟨j,e⟩ := cos_eq_zero_iff.mp hit
  have h : 0 ≤ j := by
    by_contra! neg
    have v : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [mul_neg_of_neg_of_pos (show 2*(j:ℝ)+1 < 0 by linarith) pi_pos]
  refine ⟨j.toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
  linarith

/-- Negative energies are in bijection with the strict terminal levels.
The ceiling drops a level at exact equality. -/
theorem crossing (fit : Fits s q a b) (ab : a < b) (z : Shot s a b (π/2) 0) :
    (negativeN q a b).Finite ∧
    (negativeN q a b).ncard = ⌈(z.θ b - π/2)/π⌉₊ := by
  let n := ⌈(z.θ b - π/2)/π⌉₊
  let T (E : ℝ) := (solve s ab.le (π/2) E).θ b
  have terminal : T 0 = z.θ b := le_antisymm
    (order _ z le_rfl b (right_mem_Icc.mpr ab.le))
    (order z _ le_rfl b (right_mem_Icc.mpr ab.le))
  have iff (j : ℕ) : j < n ↔ (j:ℝ)*π+π/2 < z.θ b := by
    unfold n
    rw [Nat.lt_ceil,lt_div_iff₀ pi_pos,lt_sub_iff_add_lt]
  have hit (j : ℕ) : cos ((j:ℝ)*π+π/2) = 0 := by
    rw [cos_add_pi_div_two,sin_nat_mul_pi,neg_zero]
  have atLevel (j : ℕ) (hj : j < n) : ∃ E, E ∈ negativeN q a b ∧ T E = (j:ℝ)*π+π/2 := by
    obtain ⟨E,neg,e⟩ := shootLevel (s:=s) ab (le_refl (π/2))
      (show π/2 ≤ (j:ℝ)*π+π/2 by exact le_add_of_nonneg_left (by positivity))
      (by change _ < T 0; rw [terminal]; exact (iff j).mp hj)
    exact ⟨E,(eigen_iff fit ab.le (solve s ab.le (π/2) E)).mpr
      ⟨neg,by rw [e,hit]⟩,e⟩
  choose f hf tf using atLevel
  have covers (E : ℝ) (h : E ∈ negativeN q a b) : ∃ j, ∃ hj : j < n, f j hj = E := by
    let u := solve s ab.le (π/2) E
    obtain ⟨neg,k⟩ := (eigen_iff fit ab.le u).mp h
    obtain ⟨j,e⟩ := level (nonneg u (by positivity) b (right_mem_Icc.mpr ab.le)) k
    have jn := (iff j).mpr (by
      rw [← e]
      exact (order u z neg.le b (right_mem_Icc.mpr ab.le)).lt_of_ne
        (fun eq => separate ab u z neg eq k))
    refine ⟨j,jn,?_⟩
    let v := solve s ab.le (π/2) (f j jn)
    have same : v.θ b = u.θ b := (tf j jn).trans e.symm
    rcases lt_trichotomy (f j jn) E with l|l|l
    · exact (separate ab v u l same (by rw [same]; exact k)).elim
    · exact l
    · exact (separate ab u v l same.symm k).elim
  constructor
  · apply (finite_range (fun i : Fin n => f i.val i.isLt)).subset
    intro E h
    obtain ⟨j,hj,e⟩ := covers E h
    exact ⟨⟨j,hj⟩,e⟩
  · apply Set.ncard_eq_of_bijective f covers hf
    intro i j hi hj e
    have eq := tf i hi
    rw [e,tf] at eq
    exact_mod_cast (mul_right_cancel₀ pi_pos.ne' (add_right_cancel eq)).symm

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.crossing
#print axioms EccentricPolya.Shoot.simpleN
