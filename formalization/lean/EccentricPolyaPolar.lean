import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
namespace EccentricPolya.Ring
open Real Set
set_option maxHeartbeats 550000

open Complex (I)
def polar (H y t : ℝ) := Complex.exp ((H*(t-1) : ℝ) + (H*y : ℝ)*I)
def patch (T : ℝ) := Ioc 0 T ×ˢ Ioo (0:ℝ) 1
def roundRing (H : ℝ) := {z : ℂ | exp (-H) < ‖z‖ ∧ ‖z‖ < 1}

theorem polarNorm (H y t : ℝ) : ‖polar H y t‖ = exp (H*(t-1)) := by
  simp [polar,Complex.norm_exp]

theorem polarSeam {H T : ℝ} (wrap : H*T = 2*π) (t : ℝ) :
    polar H 0 t = polar H T t := by
  simp only [polar,wrap,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  exact (Complex.exp_periodic _).symm

theorem polarChart {H T : ℝ} (hp : 0 < H) (wrap : H*T = 2*π) :
    BijOn (polar H).uncurry (patch T) (roundRing H) := by
  let f (p : ℝ × ℝ) : ℂ := (H*(p.2-1) : ℝ) + (H*p.1-π : ℝ)*I
  have re p : (f p).re = H*(p.2-1) := by simp [f]
  have im p : (f p).im = H*p.1-π := by simp [f]
  have turn p : Complex.exp (f p) = -(polar H).uncurry p := by
    have e := Complex.exp_add (f p) (π*I)
    rw [Complex.exp_pi_mul_I,mul_neg_one] at e
    rw [← neg_eq_iff_eq_neg,← e]
    unfold f Function.uncurry polar
    congr 1; push_cast; ring
  have angle p (h : p ∈ patch T) : -π < (f p).im ∧ (f p).im ≤ π := by
    rw [im]
    constructor <;> linarith only [wrap,mul_pos hp h.1.1,mul_le_mul_of_nonneg_left h.1.2 hp.le]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨y,t⟩ ⟨hy,ht⟩
    simp only [roundRing,mem_ofPred_eq,Function.uncurry,polarNorm,exp_lt_exp,
      exp_lt_one_iff]
    constructor <;> linarith only [mul_pos hp ht.1,mul_lt_mul_of_pos_left ht.2 hp]
  · intro p h q k eq
    have j := Complex.exp_inj_of_neg_pi_lt_of_le_pi (angle p h).1 (angle p h).2
      (angle q k).1 (angle q k).2 (by rw [turn,turn,eq])
    apply Prod.ext
    · have e := congrArg Complex.im j
      rw [im,im] at e
      exact mul_left_cancel₀ hp.ne' (by linarith : H*p.1 = H*q.1)
    · have e := congrArg Complex.re j
      rw [re,re] at e
      exact mul_left_cancel₀ hp.ne' (by linarith : H*p.2 = H*q.2)
  intro z hz
  have zp := (exp_pos _).trans hz.1
  let w := Complex.log (-z)
  have rw' : w.re = log ‖z‖ := by simp [w,Complex.log_re]
  have iw : w.im ∈ Ioc (-π) π := by simpa [w,Complex.log_im] using Complex.arg_mem_Ioc (-z)
  have lo : -H < w.re := by rw [rw']; exact (lt_log_iff_exp_lt zp).mpr hz.1
  have hi : w.re < 0 := by rw [rw']; exact log_neg zp hz.2
  let p := ((w.im+π)/H,w.re/H+1)
  refine ⟨p,⟨⟨div_pos (by linarith only [iw.1]) hp,(div_le_iff₀ hp).mpr (by linarith only [iw.2,wrap])⟩,
    ⟨by dsimp [p]; rw [← neg_lt_iff_pos_add,lt_div_iff₀ hp]; linarith,
     by dsimp [p]; linarith only [div_neg_of_neg_of_pos hi hp]⟩⟩,?_⟩
  have e : f p = w := by
    apply Complex.ext
    · rw [re]; dsimp [p]; field_simp; ring
    · rw [im]; dsimp [p]; field_simp; ring
  apply neg_injective
  rw [← turn,e]
  exact Complex.exp_log (neg_ne_zero.mpr (norm_pos_iff.mp zp))

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.polarChart
