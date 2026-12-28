import EccentricPolyaNodal
import EccentricPolyaFree

noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1600000
variable {s : Scale} {a b x l r d E : ℝ} {q u v : ℝ → ℝ}

private theorem restrictTrial (h : Sobolev a b u v) (al : a ≤ l) (lr : l ≤ r) (rb : r ≤ b) :
    Sobolev l r u v := by
  obtain ⟨iv,iv2,cu,ft⟩ := h
  have ab := al.trans (lr.trans rb)
  have sub : uIcc l r ⊆ uIcc a b := by
    rw [uIcc_of_le lr,uIcc_of_le ab]
    exact Icc_subset_Icc al rb
  refine ⟨iv.mono_set sub,iv2.mono_set sub,cu.mono (Icc_subset_Icc al rb),?_⟩
  intro t ht
  have i : IntervalIntegrable v volume a l :=
    iv.mono_set (by rw [uIcc_of_le al,uIcc_of_le ab]; exact Icc_subset_Icc le_rfl (lr.trans rb))
  have j : IntervalIntegrable v volume l t :=
    iv.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le ab]; exact Icc_subset_Icc al (ht.2.trans rb))
  linarith only [integral_add_adjacent_intervals i j,ft l ⟨al,lr.trans rb⟩,
    ft t (Icc_subset_Icc al rb ht)]

/-- At most k trace constraints make the form nonnegative. A terminal
half-wave ending with nonnegative slope needs no extra constraint. -/
theorem nodalPins (ab : a < b) (cq : Continuous q) (fit : Fits s q a b)
    (z : Shot s a b x E) (start : x = 0 ∨ x = π/2)
    (k : ℕ) (cap : z.θ b ≤ k*π+π/2) :
    ∃ p : Fin k → ℝ, ∀ u v, Sobolev a b u v → (x = 0 → u a = 0) →
      (∀ i, u (p i) = 0) → 0 ≤ form (fun t => q t+E) a b u v := by
  induction k generalizing a x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add] at cap
    exact ⟨fun _ => b,fun _ _ h l _ => oneCell ab cq fit z start
      (by linarith [pi_pos]) h l (.inl cap)⟩
  | succ k ih =>
    by_cases small : z.θ b ≤ π
    · exact ⟨fun _ => b,fun _ _ h l pins => oneCell ab cq fit z start small h l (.inr (pins 0))⟩
    have low : z.θ a < π := by rw [z.start]; rcases start with e|e <;> linarith [pi_pos]
    obtain ⟨c,hc,ec⟩ := intermediate_value_Icc ab.le z.cont
      (show π ∈ Icc (z.θ a) (z.θ b) from ⟨low.le,le_of_not_ge small⟩)
    have ac := hc.1.lt_of_ne (fun e => low.ne (e ▸ ec : z.θ a = π))
    have cb := hc.2.lt_of_ne (fun e => small (((congrArg z.θ e).symm.trans ec).le))
    have sub : ∀ {i j : ℝ}, a ≤ i → j ≤ b → Fits s q i j :=
      fun ai jb => ⟨fun t ht => fit.square t (Icc_subset_Icc ai jb ht),
        fun t ht => fit.dp t (Icc_subset_Icc ai jb ht)⟩
    let left : Shot s a c x E := ⟨z.θ,z.start,fun t ht => z.ode t (Icc_subset_Icc le_rfl hc.2 ht)⟩
    have eq : z.θ c-π = 0 := sub_eq_zero.mpr ec
    obtain ⟨p,good⟩ := ih cb (sub hc.1 le_rfl) (z.tail hc) (.inl eq)
      (by change z.θ b-π ≤ _; push_cast at cap; linarith)
    refine ⟨Fin.cons c p,?_⟩
    intro U V h l pins
    have mid : U c = 0 := by simpa using pins 0
    have h₁ := restrictTrial h le_rfl ac.le cb.le
    have h₂ := restrictTrial h ac.le cb.le le_rfl
    have L := oneCell ac cq (sub le_rfl cb.le) left start ec.le h₁ l (.inr mid)
    have R := good U V h₂ (fun _ => mid) (fun i => by simpa using pins i.succ)
    have fi {i j : ℝ} (ij : i < j) (t : Sobolev i j U V) :
        IntervalIntegrable (fun y => V y^2-(q y+E)*U y^2) volume i j :=
      t.2.1.sub (((cq.add continuous_const).continuousOn.mul (t.2.2.1.pow 2)).intervalIntegrable_of_Icc ij.le)
    unfold form
    rw [← integral_add_adjacent_intervals (fi ac h₁) (fi cb h₂)]
    exact add_nonneg L R

theorem shiftedCap (ab : a < b) (cq : Continuous q) (fit : Fits s q a b)
    (z : Shot s a b (π/2) E) (k : ℕ) (cap : z.θ b ≤ k*π+π/2) :
    index false (fun t => q t+E) a b ≤ (k:ℕ∞) := by
  obtain ⟨p,good⟩ := nodalPins ab cq fit z (.inr rfl) k cap
  have upper : index false (fun t => q t+E) a b ≤ (k:ℕ∞) := by
    refine iSup_le fun n => iSup_le fun neg => ENat.natCast_le_natCast.mpr ?_
    by_contra! big
    obtain ⟨U,V,t⟩ := neg
    let P : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) := {
      toFun := fun z i => mix z U (p i)
      map_add' := by intros; funext; simp [mix,add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [mix,Finset.mul_sum,mul_assoc] }
    obtain ⟨y,ny,ker⟩ := Analytic.escape P (by
      simp only [Module.finrank_pi,Fintype.card_fin]; exact big)
    obtain ⟨h,_,bad⟩ := t y
    exact (bad ny).not_ge (good _ _ h (by intro e; linarith [pi_pos]) (fun i => congrFun ker i))
  exact upper

theorem freeCrossing (ab : a < b) (cq : Continuous q) (fit : Fits s q a b)
    (z : Shot s a b (π/2) 0) :
    index false q a b = ((negativeN q a b).ncard : ℕ∞) ∧
      (index false q a b).toNat = ⌈(z.θ b - π/2)/π⌉₊ := by
  obtain ⟨fin,count⟩ := crossing fit ab z
  let k := (negativeN q a b).ncard
  have cap : z.θ b ≤ k*π+π/2 := by
    have h : (z.θ b-π/2)/π ≤ (k:ℝ) := by unfold k; rw [count]; exact Nat.le_ceil _
    linarith [(div_le_iff₀ pi_pos).mp h]
  have upper : index false q a b ≤ (k:ℕ∞) := by
    simpa only [add_zero] using shiftedCap ab cq fit z k cap
  have lower := ENat.natCast_le_natCast.mpr (spectralTrials ab cq fin)
  rw [ENat.natCast_toNat (finiteIndex ab cq false)] at lower
  have eq := le_antisymm upper lower
  exact ⟨eq,by rw [eq,ENat.toNat_natCast]; exact count⟩

/-- The strict physical free index equals both the classical count and
the natural ceiling, including an exact endpoint crossing. -/
theorem physicalNeumannLaw (ab : a < b) (cq : Continuous q)
    (dq : ∀ t ∈ Icc a b, HasDerivAt q d t) (pos : ∀ t ∈ Icc a b, 0 < q t) :
    (negativeN q a b).Finite ∧ index false q a b = ((negativeN q a b).ncard : ℕ∞) ∧
    ∃ θ : ℝ → ℝ, θ a = π/2 ∧
      (∀ t ∈ Icc a b, HasDerivAt θ (√(q t)+d/(4*q t)*sin (2*θ t)) t) ∧
      (index false q a b).toNat = ⌈(θ b - π/2)/π⌉₊ := by
  obtain ⟨s,fit,eq⟩ := scale ab.le cq dq pos
  let z := solve s ab.le (π/2) 0
  obtain ⟨idn,count⟩ := freeCrossing ab cq fit z
  refine ⟨(crossing fit ab z).1,idn,z.θ,z.start,?_,count⟩
  intro t ht
  simpa only [rhs,(eq t ht).1,(eq t ht).2,zero_div,zero_mul,add_zero] using z.ode t ht

theorem firstFree : index false (fun _ => π^2) 0 1 = 1 := by
  have eq := (physicalNeumannLaw (q:=fun _ => π^2) (d:=0) zero_lt_one continuous_const
    (fun t _ => hasDerivAt_const t _) (fun _ _ => by positivity)).2.1
  simpa [firstNeumann] using eq

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.nodalPins
#print axioms EccentricPolya.Shoot.freeCrossing
#print axioms EccentricPolya.Shoot.physicalNeumannLaw
#print axioms EccentricPolya.Shoot.firstFree
#print axioms EccentricPolya.Shoot.shiftedCap
