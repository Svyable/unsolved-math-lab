import EccentricPolyaPoisson
import EccentricPolyaMobius
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

def radius (H t : ℝ) := exp (H*(t-1))
def speed (a H x : ℝ) : Field := fun y t => x*H*exp (logScale a (H*(t-1)) (H*y))
def weight (a H x : ℝ) : Field := fun y t => speed a H x y t ^ 2
def edge (a H x y : ℝ) := speed a H x y 1
def bulk (W : Field) (y : ℝ) := (∫ t in (0:ℝ)..1, W y t)/π

structure Chart (a H x : ℝ) : Prop where
  ha : 0 ≤ a
  lt : a < 1
  hp : 0 < H
  xp : 0 < x

variable {a H x t T l r : ℝ} (g : Chart a H x)
include g

theorem radial (ht : t ∈ Icc (0:ℝ) 1) :
    0 < radius H t ∧ radius H t ≤ 1 ∧ a*radius H t < 1 :=
  have le : radius H t ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos g.hp.le (sub_nonpos.mpr ht.2))
  ⟨exp_pos _,le,(mul_le_of_le_one_right g.ha le).trans_lt g.lt⟩

theorem speedEq (y : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    speed a H x y t = x*H*((1-a^2)*radius H t)/den (a*radius H t) (H*y) := by
  obtain ⟨rp,_,kl⟩ := radial g ht
  have ap : 0 < 1-a^2 := by nlinarith [g.ha,g.lt]
  have dp := denPos (mul_nonneg g.ha rp.le) kl (H*y)
  unfold speed logScale
  unfold radius at dp
  rw [exp_sub,exp_add,exp_log ap,exp_log dp]
  unfold radius
  ring

theorem speedC (l r : ℝ) : ContinuousOn (speed a H x).uncurry (strip l r) := by
  have ap : 0 < 1-a^2 := by nlinarith [g.ha,g.lt]
  unfold speed Function.uncurry logScale
  have c : Continuous (fun p : ℝ × ℝ => den (a*exp (H*(p.2-1))) (H*p.1)) := by
    unfold den; fun_prop
  have d := c.continuousOn.log (s:=strip l r) (by
    intro p hp
    obtain ⟨rp,_,kl⟩ := radial g hp.2
    exact (denPos (mul_nonneg g.ha rp.le) kl _).ne')
  exact continuousOn_const.mul (((continuousOn_const.add
    (continuousOn_const.mul (continuousOn_snd.sub continuousOn_const))).sub d).rexp)

theorem weightC (l r : ℝ) : ContinuousOn (weight a H x).uncurry (strip l r) :=
  (speedC g l r).pow 2

theorem edgeC : Continuous (edge a H x) := by
  rw [continuous_iff_continuousAt]
  intro y
  have h : ContinuousOn (edge a H x) (Icc (y-1) (y+1)) :=
    (speedC g _ _).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hy => ⟨hy,right_mem_Icc.mpr zero_le_one⟩)
  exact h.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem bulkInt (lr : l ≤ r) :
    IntervalIntegrable (bulk (weight a H x)) MeasureTheory.volume l r :=
  ((continuousIntegral lr (weightC g _ _)).div_const π).intervalIntegrable_of_Icc lr

theorem perimeter (wrap : H*T = 2*π) :
    (∫ y in (0:ℝ)..T, edge a H x y) = x*(2*π) := by
  have eq : edge a H x = fun y => x*H*poisson a (H*y) := by
    funext y
    unfold edge
    rw [speedEq g y (right_mem_Icc.mpr zero_le_one)]
    simp [radius,poisson]; ring
  have e := smul_integral_comp_mul_left (a:=0) (b:=T) (poisson a) H
  rw [smul_eq_mul,mul_zero,wrap,mean g.ha g.lt] at e
  rw [eq,intervalIntegral.integral_const_mul,← e]; ring

def imageRadius (a H t : ℝ) := (1-a^2)*radius H t/(1-(a*radius H t)^2)

theorem shell (wrap : H*T = 2*π) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => π*x^2*imageRadius a H t^2)
      (∫ y in (0:ℝ)..T, weight a H x y t) t := by
  obtain ⟨rp,_,kl⟩ := radial g ht
  have kn := mul_nonneg g.ha rp.le
  have kp : 0 < 1-(a*radius H t)^2 := by nlinarith
  let k := a*radius H t
  have e := smul_integral_comp_mul_left (a:=0) (b:=T) (fun z => poisson k z^2) H
  rw [smul_eq_mul,mul_zero,wrap,squareMean kn kl] at e
  have eq : (fun y => weight a H x y t) =
      fun y => (x*H*imageRadius a H t)^2*poisson k (H*y)^2 := by
    funext y
    unfold weight
    rw [speedEq g y ht,← mul_pow]
    congr 1
    unfold imageRadius poisson k
    rw [mul_assoc (x*H),div_mul_div_cancel₀ kp.ne']
    ring
  rw [eq,intervalIntegral.integral_const_mul,
    show (x*H*imageRadius a H t)^2 = (x^2*H*imageRadius a H t^2)*H by ring,mul_assoc,e]
  have d : HasDerivAt (radius H) (radius H t*H) t := by
    unfold radius; simpa only [mul_one] using (((hasDerivAt_id' t).sub_const 1).const_mul H).exp
  have j := (d.const_mul (1-a^2)).div (((d.const_mul a).pow 2).const_sub 1) kp.ne'
  convert (j.pow 2).const_mul (π*x^2) using 1
  all_goals try rfl
  simp only [Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one]
  unfold imageRadius
  field_simp
  ring

theorem total (tp : 0 < T) (wrap : H*T = 2*π) :
    (∫ y in (0:ℝ)..T, bulk (weight a H x) y) = x^2*(1-imageRadius a H 0^2) := by
  have c := weightC g 0 T
  have i : IntegrableOn (weight a H x).uncurry (uIoc 0 T ×ˢ uIoc 0 1) := by
    rw [uIoc_of_le tp.le,uIoc_of_le zero_le_one]
    exact (c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have j : IntervalIntegrable (fun t => ∫ y in (0:ℝ)..T, weight a H x y t)
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff]
    simp only [uIoc_of_le tp.le,uIoc_of_le zero_le_one] at i ⊢
    unfold IntegrableOn at *
    rw [Measure.volume_eq_prod,← Measure.prod_restrict] at i
    simp_rw [integral_of_le tp.le]
    exact i.integral_prod_right
  have ap : 0 < 1-a^2 := by nlinarith [g.ha,g.lt]
  have e : imageRadius a H 1 = 1 := by simp [imageRadius,radius,ap.ne']
  unfold bulk
  rw [intervalIntegral.integral_div,intervalIntegral_intervalIntegral_swap i,
    integral_eq_sub_of_hasDerivAt (fun t ht => shell g wrap (by rwa [uIcc_of_le zero_le_one] at ht)) j,e]
  field_simp

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.perimeter
#print axioms EccentricPolya.Ring.total
