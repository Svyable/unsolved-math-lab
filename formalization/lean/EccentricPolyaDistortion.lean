import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace EccentricPolya.Thin
open Real
noncomputable section
set_option maxHeartbeats 2000000

def den (k t : ℝ) := 1+k^2+2*k*cos t
def first (k t p q : ℝ) := 2*k*(p*(k+cos t)-q*sin t)
def second (k t p q : ℝ) := 2*k*(p^2*(2*k+cos t)-2*p*q*sin t-q^2*cos t)

private theorem controls {k t p q a : ℝ} (hk : 0 ≤ k) (ka : k ≤ a) (ha : a < 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    (1-a)^2 ≤ den k t ∧ |first k t p q| ≤ 4*√(den k t) ∧ |second k t p q| ≤ 12 := by
  have kl := ka.trans ha.le
  have lo : (1-a)^2 ≤ den k t := by
    unfold den
    nlinarith [mul_nonneg hk (show 0 ≤ 1+cos t by linarith [neg_one_le_cos t]),
      mul_nonneg (sub_nonneg.mpr ka) (show 0 ≤ 2-a-k by linarith)]
  have circle : (k+cos t)^2+(sin t)^2 = den k t := by
    unfold den; linarith [sin_sq_add_cos_sq t]
  have c : |k+cos t| ≤ √(den k t) :=
    (le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (sin t)]))
  have s : |sin t| ≤ √(den k t) :=
    (le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (k+cos t)]))
  have m {x y A B : ℝ} (u : |x| ≤ A) (v : |y| ≤ B) : |x*y| ≤ A*B := by
    rw [abs_mul]; exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
  have sub {x y A B : ℝ} (u : |x| ≤ A) (v : |y| ≤ B) : |x-y| ≤ A+B :=
    (abs_sub _ _).trans (add_le_add u v)
  have two : |2*k| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  refine ⟨lo,?_,?_⟩
  · exact (m two (sub (m hp c) (m hq s))).trans (by linarith)
  · have b : |2*k+cos t| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith [neg_one_le_cos t,cos_le_one t]
    unfold second
    rw [sq p,sq q]
    exact (m two (sub (sub (m (m hp hp) b)
      (m (m (m (show |(2:ℝ)| ≤ 2 by norm_num) hp) hq) (abs_sin_le_one t)))
      (m (m hq hq) (abs_cos_le_one t)))).trans (by norm_num)

def logScale (a u t : ℝ) := log (1-a^2) + u - log (den (a*exp u) t)
def slope (k t p q : ℝ) := p - first k t p q / den k t
def curve (k t p q : ℝ) := -((second k t p q * den k t - first k t p q ^ 2) / den k t ^ 2)

/-- All line directions with components bounded by one. The clearance
does not occur. Multiplying by the strip height cancels the denominator. -/
theorem distortion {a u t p q : ℝ} (ha : 0 ≤ a) (lt : a < 1) (hu : u ≤ 0)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
    let k := a*exp u
    HasDerivAt (fun x => logScale a (u+p*x) (t+q*x)) (slope k t p q) 0 ∧
    HasDerivAt (fun x => slope (a*exp (u+p*x)) (t+q*x) p q) (curve k t p q) 0 ∧
    |slope k t p q| ≤ 5/(1-a) ∧ |curve k t p q| ≤ 28/(1-a)^2 := by
  let k := a*exp u
  have ka : k ≤ a := mul_le_of_le_one_right ha (exp_le_one_iff.mpr hu)
  obtain ⟨lo,hf,hs⟩ := controls (t:=t) (show 0 ≤ k by unfold k; positivity) ka lt hp hq
  have gap := sub_pos.mpr lt
  have dp : 0 < den k t := lt_of_lt_of_le (by positivity) lo
  have U : HasDerivAt (fun x => u+p*x) p 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul p).const_add u)
  have T : HasDerivAt (fun x => t+q*x) q 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul q).const_add t)
  have K := U.exp.const_mul a
  have D : HasDerivAt (fun x => den (a*exp (u+p*x)) (t+q*x)) (first k t p q) 0 := by
    convert (((K.pow 2).const_add 1).add ((K.const_mul 2).mul T.cos)) using 1
    all_goals first | rfl | (simp [first,k]; ring)
  have G : HasDerivAt (fun x => first (a*exp (u+p*x)) (t+q*x) p q) (second k t p q) 0 := by
    convert ((K.const_mul 2).mul (((K.add T.cos).const_mul p).sub (T.sin.const_mul q))) using 1
    all_goals first | rfl | (simp [second,k]; ring)
  have nz : den (a*exp (u+p*0)) (t+q*0) ≠ 0 := by simpa [k] using dp.ne'
  refine ⟨?_,?_,?_,?_⟩
  · convert (U.const_add (log (1-a^2))).sub (D.log nz) using 1
    all_goals first | rfl | simp [slope,k]
  · convert (G.div D nz).const_sub p using 1
    all_goals first | rfl | (simp [curve,k]; ring)
  · have v : |first k t p q / den k t| ≤ 4/(1-a) := by
      rw [abs_div,abs_of_pos dp,div_le_div_iff₀ dp gap]
      have s := mul_le_mul hf (le_sqrt_of_sq_le lo) gap.le (by positivity)
      linarith only [s,sq_sqrt dp.le]
    change |p-first k t p q / den k t| ≤ _
    apply (abs_sub _ _).trans
    apply (add_le_add hp v).trans
    field_simp
    linarith
  · change |curve k t p q| ≤ _
    unfold curve
    rw [abs_neg,abs_div,abs_of_pos (by positivity : 0 < den k t ^2)]
    have f2 := pow_le_pow_left₀ (abs_nonneg _) hf 2
    rw [sq_abs,mul_pow,sq_sqrt dp.le] at f2
    have b := abs_sub (second k t p q * den k t) (first k t p q^2)
    rw [abs_mul,abs_of_pos dp,abs_of_nonneg (sq_nonneg (first k t p q))] at b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul (show |second k t p q * den k t - first k t p q^2| ≤ 28*den k t by
      linarith only [b,f2,mul_le_mul_of_nonneg_right hs dp.le]) lo (sq_nonneg _) (by positivity)).trans
      (by apply le_of_eq; ring)

private theorem expError {z : ℝ} (hz : z ≤ 1/2) :
    1+z ≤ exp z ∧ exp z ≤ 1+z+2*z^2 := by
  refine ⟨by linarith [add_one_le_exp z],?_⟩
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
  rw [← exp_add,neg_add_cancel,exp_zero] at e
  apply le_of_mul_le_mul_left _ (show 0 < 1-z by linarith)
  linarith only [e,mul_nonneg (sq_nonneg z) (show 0 ≤ 1-2*z by linarith)]

/-- One fixed cell radius L, with displacement (Lp,Lq). The same downward
shift works for every point, so the lower comparison is affine. -/
theorem minorant {a u t p q L : ℝ} (ha : 0 ≤ a) (lt : a < 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hL : 0 < L) (size : 20*L ≤ 1-a)
    (strip : ∀ x ∈ Set.Icc 0 L, u+p*x ≤ 0) :
    let f := exp (2*(logScale a (u+p*L) (t+q*L) - logScale a u t))
    let g := 1 + 2*L*slope (a*exp u) t p q - 56*(L/(1-a))^2
    g ≤ f ∧ f-g ≤ 312*(L/(1-a))^2 := by
  let F x := logScale a (u+p*x) (t+q*x)
  let G x := slope (a*exp (u+p*x)) (t+q*x) p q
  let H x := curve (a*exp (u+p*x)) (t+q*x) p q
  have jets (x : ℝ) (hx : x ∈ Set.Icc 0 L) :
      HasDerivAt F (G x) x ∧ HasDerivAt G (H x) x ∧
      |G x| ≤ 5/(1-a) ∧ |H x| ≤ 28/(1-a)^2 := by
    obtain ⟨d,e,b,c⟩ := distortion (t:=t+q*x) ha lt (strip x hx) hp hq
    have tr : HasDerivAt (fun y => y-x) 1 x := (hasDerivAt_id' x).sub_const x
    have A : HasDerivAt (fun y => F (x+y)) (G x) 0 := by
      convert d using 1
      all_goals funext y; simp only [F,mul_add,add_assoc]
    have B : HasDerivAt (fun y => G (x+y)) (H x) 0 := by
      convert e using 1
      all_goals funext y; simp only [G,mul_add,add_assoc]
    refine ⟨?_,?_,b,c⟩
    · have v := (show HasDerivAt (fun y => F (x+y)) (G x) (x-x) by simpa using A).comp (h := fun y => y-x) x tr
      simpa [Function.comp_def] using v
    · have v := (show HasDerivAt (fun y => G (x+y)) (H x) (x-x) by simpa using B).comp (h := fun y => y-x) x tr
      simpa [Function.comp_def] using v
  obtain ⟨v,hv,ev⟩ := exists_hasDerivAt_eq_slope F G hL
    (fun x hx => (jets x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (jets x (Set.Ioo_subset_Icc_self hx)).1)
  obtain ⟨w,hw,ew⟩ := exists_hasDerivAt_eq_slope G H hv.1
    (fun x hx => (jets x ⟨hx.1,hx.2.trans hv.2.le⟩).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (jets x ⟨hx.1.le,(hx.2.trans hv.2).le⟩).2.1)
  rw [sub_zero,eq_div_iff hL.ne'] at ev
  rw [sub_zero,eq_div_iff hv.1.ne'] at ew
  have b := (jets v (Set.Ioo_subset_Icc_self hv)).2.2.1
  have c := (jets w ⟨hw.1.le,(hw.2.trans hv.2).le⟩).2.2.2
  have gap := sub_pos.mpr lt
  have r : |G v-G 0| ≤ 28/(1-a)^2*L := by
    rw [← ew,abs_mul,abs_of_pos hv.1]
    exact mul_le_mul c hv.2.le hv.1.le (by positivity)
  have e : |2*(F L-F 0)-2*L*G 0| ≤ 56*(L/(1-a))^2 := by
    rw [← ev,show 2*(G v*L)-2*L*G 0 = (G v-G 0)*(2*L) by ring,abs_mul,
      abs_of_pos (show 0 < 2*L by positivity)]
    exact (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ 2*L)).trans (by apply le_of_eq; rw [div_pow]; ring)
  have z : |2*(F L-F 0)| ≤ 10*(L/(1-a)) := by
    rw [← ev,abs_mul,abs_mul,abs_of_pos hL,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right b hL.le,show 5/(1-a)*L = 5*(L/(1-a)) by ring]
  have small : 10*(L/(1-a)) ≤ 1/2 := by field_simp; linarith
  obtain ⟨l,h⟩ := expError ((le_abs_self _).trans (z.trans small))
  have sq := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at sq
  obtain ⟨el,eh⟩ := abs_le.mp e
  have f0 : F 0 = logScale a u t := by simp [F]
  have g0 : G 0 = slope (a*exp u) t p q := by simp [G]
  dsimp only
  rw [← f0,← g0]
  change 1 + 2*L*G 0 - 56*(L/(1-a))^2 ≤ exp (2*(F L-F 0)) ∧
    exp (2*(F L-F 0)) - (1 + 2*L*G 0 - 56*(L/(1-a))^2) ≤ _
  constructor <;> linarith only [el,eh,l,h,sq]

end
end EccentricPolya.Thin
#print axioms EccentricPolya.Thin.distortion
#print axioms EccentricPolya.Thin.minorant
