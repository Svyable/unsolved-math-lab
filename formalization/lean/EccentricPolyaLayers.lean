import EccentricPolyaSlice
import EccentricPolyaTransverse
noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000

variable {q : ℝ → ℝ} {s : Scale} {a e X r : ℝ}

theorem sumInt {ι : Type} {a b : ℝ} {f : ι → ℝ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  rw [show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by funext x; simp only [Finset.sum_apply]]
  exact IntervalIntegrable.sum s h

def bar (r v : ℝ) := ({x | x ≤ min r (65/64)} : Set ℝ).indicator (fun _ => (1:ℝ)) v

theorem barInt (r : ℝ) : IntervalIntegrable (bar r) volume 0 (65/64) := by
  apply Antitone.intervalIntegrable
  intro u v uv
  unfold bar
  by_cases hv : v ≤ min r (65/64)
  · simp only [Set.indicator,mem_ofPred_eq,if_pos hv,if_pos (uv.trans hv),le_refl]
  · simp only [Set.indicator,mem_ofPred_eq,if_neg hv]; split <;> norm_num

theorem barCost (hr : 0 ≤ r) : (∫ v in (0:ℝ)..65/64, bar r v) ≤ r := by
  have h : min r (65/64) ∈ Icc (0:ℝ) (65/64) := ⟨le_min hr (by norm_num),min_le_right _ _⟩
  unfold bar
  rw [intervalIntegral.integral_indicator h,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]
  exact min_le_left _ _

theorem layers (fit : Fits s q 0 1) (cq : Continuous q)
    (m : Modes q 0 1 (levelCount s 0) false)
    (hit : ∀ i, terminal s (m.E i) = (i.val:ℝ)*π+π/2)
    (hX : 1024 ≤ X) (band : ∀ t ∈ Icc (0:ℝ) 1, 1-1/4096 ≤ a+e*t ∧ a+e*t ≤ 1+1/4096)
    (neg : r ≤ 0) (eq : ∀ t, X^2*(a+e*t) = q t+r) :
    X^2*(a+e/2)/4+X/4 ≤ ∑ i, √(r-m.E i) := by
  have xp : 0 < X := by linarith
  let R i := √(r-m.E i)/X
  have rp i : 0 ≤ R i := by unfold R; positivity
  have le (v : ℝ) (hv : v ∈ Icc (0:ℝ) (65/64)) :
      count (fun t => a+e*t) X v ≤ ∑ i, bar (R i) v := by
    unfold count
    rw [show potential (fun t => a+e*t) X v = (fun t => q t+(r-X^2*v^2)) by
      funext t; unfold potential; linarith only [eq t]]
    apply layer fit cq m hit _ (by linarith [show 0 ≤ X^2*v^2 by positivity])
    · intro i
      unfold bar Set.indicator
      split <;> norm_num
    · intro i hi
      have h : v ≤ R i := by
        rw [show R i = _ from rfl,le_div_iff₀ xp]
        exact le_sqrt_of_sq_le (by linarith only [hi])
      exact le_of_eq (Set.indicator_of_mem (show v ∈ {x | x ≤ min (R i) (65/64)} from le_min h hv.2) (fun _ => (1:ℝ))).symm
  have c := slice a e X hX band
  have j := integral_mono_on (by norm_num : (0:ℝ) ≤ 65/64)
    (countIntegrable (X:=X) (show Continuous (fun t : ℝ => a+e*t) by fun_prop) le_rfl (by norm_num))
    (sumInt (s:=Finset.univ) (f:=fun i => bar (R i)) (fun i _ => barInt _)) le
  rw [intervalIntegral.integral_finsetSum (fun i _ => barInt (R i))] at j
  have h := c.trans (j.trans (Finset.sum_le_sum (fun i _ => barCost (rp i))))
  unfold R at h
  rw [← Finset.sum_div,le_div_iff₀ xp] at h
  linarith

theorem highFamily {L b : ℝ} (lp : 0 < L) (hX : 1024 ≤ X)
    (band : ∀ y ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) 1,
      |a+b*y+e*t-1| ≤ 1/65536) :
    ∃ (Q : ℝ → ℝ) (n : ℕ) (m : Modes Q 0 1 n false) (A B : ℝ),
      Continuous Q ∧ (n:ℝ) ≤ 2*X ∧
      (∀ y t, Q t+(A+B*y) = X^2*(a+b*y+e*t)) ∧
      L*X^2*(a+b*L/2+e/2)/4+L*X/4 ≤
        ∑ i, ∫ y in (0:ℝ)..L, √((A-m.E i)+B*y) := by
  have xp : 0 < X := by linarith
  let Q t := X^2*(1+1/65536+e*t)
  have cq : Continuous Q := by unfold Q; fun_prop
  have et (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |e*t| ≤ 1/32768 := by
    have h := band 0 (left_mem_Icc.mpr lp.le)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (h t ht)).1,(abs_le.mp (h t ht)).2,
      (abs_le.mp (h 0 (left_mem_Icc.mpr zero_le_one))).1,(abs_le.mp (h 0 (left_mem_Icc.mpr zero_le_one))).2]
  obtain ⟨s,fit,_⟩ := scale zero_le_one cq (d:=X^2*e)
    (fun t _ => by simpa only [Q,mul_one] using (((hasDerivAt_id' t).const_mul e).const_add
      (1+1/65536)).const_mul (X^2))
    (fun t ht => mul_pos (by positivity) (by linarith [(abs_le.mp (et t ht)).1]))
  obtain ⟨m,hit⟩ := transverse fit
  let A := X^2*(a-(1+1/65536))
  let B := X^2*b
  have eq y t : Q t+(A+B*y) = X^2*(a+b*y+e*t) := by unfold Q A B; ring
  refine ⟨Q,_,m,A,B,cq,?_,eq,?_⟩
  · let u : Scale := ⟨fun _ => 2*X,fun _ => 0,continuous_const,continuous_const,fun _ => by positivity⟩
    have cf : Fits u (fun _ => (2*X)^2) 0 1 :=
      ⟨fun _ _ => rfl,fun t _ => by simp [u]; exact hasDerivAt_const t _⟩
    let z : Shot u 0 1 (π/2) 0 := {
      θ t := π/2+2*X*t
      start := by ring
      ode t _ := by simpa [rhs,u] using (((hasDerivAt_id' t).const_mul (2*X)).const_add (π/2)) }
    have v := indexMono zero_lt_one cq (q:=fun _ => (2*X)^2) continuous_const (by
      intro t ht
      unfold Q
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (et t ht)).2 (sq_nonneg X),sq_nonneg X])
    rw [(freeCrossing zero_lt_one cq fit (solve s zero_le_one (π/2) 0)).2,
      (freeCrossing zero_lt_one continuous_const cf z).2] at v
    apply le_trans (Nat.cast_le.mpr v)
    refine (Nat.ceil_lt_add_one (by dsimp [z]; exact div_nonneg (by linarith) pi_pos.le :
      0 ≤ (z.θ 1-π/2)/π)).le.trans ?_
    rw [← le_sub_iff_add_le,div_le_iff₀ pi_pos]
    dsimp [z]
    linarith [mul_le_mul_of_nonneg_left two_le_pi xp.le,pi_le_four]
  · let f y := X^2*(a+b*y+e/2)/4+X/4
    let g i y := √((A-m.E i)+B*y)
    have cf : Continuous f := by unfold f; fun_prop
    have cg i : Continuous (g i) := by unfold g; fun_prop
    have bound y (hy : y ∈ Icc 0 L) : f y ≤ ∑ i, g i y := by
      have nn : A+B*y ≤ 0 := by
        have h := (abs_le.mp (band y hy 0 (left_mem_Icc.mpr zero_le_one))).2
        unfold A B
        linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg X)]
      have h := layers fit cq m hit (a:=a+b*y) (e:=e) hX (fun t ht => by
        obtain ⟨l,r⟩ := abs_le.mp (band y hy t ht)
        constructor <;> linarith) nn (fun t => (eq y t).symm)
      simpa only [g,show ∀ i, A+B*y-m.E i = A-m.E i+B*y by intro; ring] using h
    have ig i := (cg i).intervalIntegrable 0 L (μ:=volume)
    have h := integral_mono_on lp.le (cf.intervalIntegrable _ _)
      (sumInt (s:=Finset.univ) (f:=g) (fun i _ => ig i)) bound
    rw [intervalIntegral.integral_finsetSum (fun i _ => ig i)] at h
    refine le_trans (le_of_eq ?_) h
    rw [integral_eq_sub_of_hasDerivAt (f:=fun y => X^2*((a+e/2)*y+b*y^2/2)/4+X*y/4)
      _ (cf.intervalIntegrable _ _)]
    · ring
    intro y _
    convert (((((hasDerivAt_id' y).const_mul (a+e/2)).add
      ((((hasDerivAt_id' y).pow 2).const_mul b).div_const 2)).const_mul (X^2)).div_const 4).add
      (((hasDerivAt_id' y).const_mul X).div_const 4) using 1
    all_goals first | rfl | unfold f; ring

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.highFamily
