import EccentricPolyaCylinder
import EccentricPolyaPolar
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

def diskMap (a : ℝ) (z : ℂ) := (z+a)/(1+a*z)
def domain (d r : ℝ) := {z : ℂ | ‖z‖ < 1 ∧ r < ‖z-d‖}
def point (a H σ : ℝ) (p : ℝ × ℝ) := (σ:ℂ)*diskMap a (polar H p.1 p.2)

theorem diskNonzero {z : ℂ} {a : ℝ} (lt : |a| < 1) (hz : ‖z‖ ≤ 1) :
    1+(a:ℂ)*z ≠ 0 := by
  intro h
  have eq : (a:ℂ)*z = -1 := by linear_combination h
  have j := congrArg norm eq
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,norm_one] at j
  exact lt.not_ge (j ▸ mul_le_of_le_one_right (abs_nonneg a) hz : 1 ≤ |a|)

theorem sqPlane (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; ring

theorem insideDisk {z : ℂ} {a : ℝ} (lt : |a| < 1) (hz : ‖z‖ < 1) :
    ‖diskMap a z‖ < 1 := by
  unfold diskMap
  rw [norm_div,div_lt_one (norm_pos_iff.mpr (diskNonzero lt hz.le))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  have j : a^2 < 1 := by nlinarith [(abs_lt.mp lt).1,(abs_lt.mp lt).2]
  have e : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
  rw [sqPlane] at e
  rw [sqPlane,sqPlane]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  linarith only [mul_pos (sub_pos.mpr j) (sub_pos.mpr e)]

theorem inverseDisk {z : ℂ} {a : ℝ} (lt : |a| < 1) (hz : ‖z‖ < 1) :
    diskMap (-a) (diskMap a z) = z := by
  have h := diskNonzero lt hz.le
  have j := diskNonzero (a:=-a) (by rwa [abs_neg]) (insideDisk lt hz).le
  apply (div_eq_iff j).mpr
  unfold diskMap
  push_cast
  have eq := div_mul_cancel₀ (z+(a:ℂ)) h
  linear_combination eq


theorem identify {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (inside : d+r < 1) :
    ∃ a H : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 < H ∧
      imageRadius a H 0 = r ∧ (1-r ≤ 1/8 → H ≤ 4*(1-r)*(1-a)) ∧
      BijOn (diskMap a) (roundRing H) (domain d r) := by
  obtain ⟨a,s,ha,lt,sp,sl,id,eq⟩ := annulus hd hr inside
  have al : |a| < 1 := by rwa [abs_of_nonneg ha]
  have pos : 0 < 1-a^2*s^2 := by
    nlinarith [mul_lt_mul_of_pos_right (show a^2 < 1 by nlinarith) (sq_pos_of_pos sp)]
  let H := -log s
  have back : exp (-H) = s := by simp [H,exp_log sp]
  refine ⟨a,H,ha,lt,neg_pos.mpr (log_neg sp sl),?_,
    fun thin => stripHeight ha lt sp sl (by linarith) thin id,?_⟩
  · have e : radius H 0 = s := by simp [radius,back]
    rw [imageRadius,e,mul_pow,div_eq_iff pos.ne']
    linarith only [id]
  have iff (z : ℂ) (hz : ‖z‖ < 1) : diskMap (-a) z ∈ roundRing H ↔ z ∈ domain d r := by
    have j := eq z.re z.im (by rw [← sqPlane]; nlinarith [norm_nonneg z])
    have inv := insideDisk (a:=-a) (by rwa [abs_neg]) hz
    change exp (-H) < ‖diskMap (-a) z‖ ∧ ‖diskMap (-a) z‖ < 1 ↔ ‖z‖ < 1 ∧ r < ‖z-d‖
    rw [back,and_iff_left inv,and_iff_right hz,diskMap,norm_div,lt_div_iff₀
      (norm_pos_iff.mpr (diskNonzero (a:=-a) (by rwa [abs_neg]) hz.le)),
      ← sq_lt_sq₀ (mul_nonneg sp.le (norm_nonneg _)) (norm_nonneg _),
      ← sq_lt_sq₀ hr.le (norm_nonneg _),mul_pow,sqPlane,sqPlane,sqPlane]
    simp only [Complex.ofReal_neg,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.one_re,Complex.one_im]
    have ok := j.2.2
    ring_nf at ok ⊢
    exact ok
  refine ⟨fun z hz => ?_,fun z hz w hw e => ?_,fun z hz => ?_⟩
  · rw [← iff _ (insideDisk al hz.2),inverseDisk al hz.2]
    exact hz
  · exact (inverseDisk al hz.2).symm.trans ((congrArg (diskMap (-a)) e).trans (inverseDisk al hw.2))
  · exact ⟨_,(iff z hz.1).mpr hz,by simpa using inverseDisk (a:=-a) (by rwa [abs_neg]) hz.1⟩

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.identify
