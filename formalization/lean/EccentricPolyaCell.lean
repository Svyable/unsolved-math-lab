import EccentricPolyaCylinder
import EccentricPolyaMixed
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

def cost : ℝ := 338540800
structure Small (a H x h : ℝ) extends Chart a H x where
  pos : 0 < h
  thin : h ≤ 1/1100000000
  gap : H ≤ 4*h*(1-a)
  freq : 1 ≤ 8*h*x

variable {a H x h l L : ℝ} (g : Small a H x h)
include g

theorem peak (y : ℝ) : speed a H x y (1/2) ≤ 8*h*x := by
  have ht : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨rp,ru,kl⟩ := radial g.toChart ht
  let k := a*radius H (1/2)
  have kn : 0 ≤ k := mul_nonneg g.ha rp.le
  have ka : k ≤ a := mul_le_of_le_one_right g.ha ru
  have dp := denPos kn kl (H*y)
  have lo : (1-a)^2 ≤ den k (H*y) := by
    unfold den
    linarith only [mul_nonneg kn (show 0 ≤ 1+cos (H*y) by linarith [neg_one_le_cos (H*y)]),
      mul_nonneg (sub_nonneg.mpr ka) (show 0 ≤ 2-a-k by linarith [g.lt,kl])]
  have ap : 0 < 1-a^2 := by nlinarith [g.ha,g.lt]
  have u : (1-a^2)*radius H (1/2) ≤ 2*(1-a) := by
    linarith [mul_le_of_le_one_right ap.le ru,sq_nonneg (1-a)]
  rw [speedEq g.toChart y ht,div_le_iff₀ dp]
  have p := g.xp
  have hp := g.pos
  have id : 0 < H := g.hp
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ x*H by positivity),
    mul_le_mul_of_nonneg_left g.gap (show 0 ≤ 2*x*(1-a) by
      have := sub_pos.mpr g.lt; positivity),
    mul_le_mul_of_nonneg_left lo (show 0 ≤ 8*h*x by positivity)]

theorem approximate (l : ℝ) (len : 512 ≤ L) (cap : L ≤ 520) :
    let X := speed a H x (l+L/2) (1/2)
    ∃ A B e : ℝ, ∀ y ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) 1,
      let W := weight a H x (l+y) t
      let G := A+B*y+e*t
      |G-1| ≤ 1/65536 ∧ X^2*G ≤ W ∧ W-X^2*G ≤ cost*h^2*W ∧ W ≤ 101/100*X^2 := by
  intro X
  let u := -H/2
  let v := H*(l+L/2)
  let k := a*exp u
  let D := H*(L/2)
  let R := D/(1-a)
  have hp := g.hp
  have ap := sub_pos.mpr g.lt
  have lp : 0 < L := by linarith
  have dp : 0 < D := by unfold D; positivity
  have rp : 0 ≤ R := by unfold R; positivity
  have rs : R ≤ 1040*h := by
    rw [show R = D/(1-a) from rfl,div_le_iff₀ ap]
    unfold D
    linarith only [g.gap,mul_le_mul_of_nonneg_left cap hp.le]
  have small : R ≤ 1/1048576 := by linarith [g.thin]
  have size : 20*D ≤ 1-a := by
    have r : D/(1-a) ≤ 1/20 := by change R ≤ _; linarith
    linarith [(div_le_iff₀ ap).mp r]
  let B := 2*H*Thin.slope k v 0 1
  let e := 2*H*Thin.slope k v 1 0
  refine ⟨1-B*(L/2)-e/2-56*R^2,B,e,?_⟩
  intro y hy t ht
  let p := (t-1/2)/(L/2)
  let q := (y-L/2)/(L/2)
  have bp : |p| ≤ 1 := by
    unfold p; rw [abs_div,abs_of_pos (half_pos lp),div_le_iff₀ (half_pos lp),abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have bq : |q| ≤ 1 := by
    unfold q; rw [abs_div,abs_of_pos (half_pos lp),div_le_iff₀ (half_pos lp),abs_le]
    constructor <;> linarith [hy.1,hy.2]
  have endu : u+p*D = H*(t-1) := by unfold u p D; field_simp; ring
  have endv : v+q*D = H*(l+y) := by unfold v q D; field_simp; ring
  have hu : u ≤ 0 := by unfold u; linarith
  have path w (hw : w ∈ Icc 0 D) : u+p*w ≤ 0 := by
    rcases le_total p 0 with c|c
    · exact add_nonpos hu (mul_nonpos_of_nonpos_of_nonneg c hw.1)
    linarith only [mul_le_mul_of_nonneg_left hw.2 c,endu,
      mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr ht.2)]
  let f := exp (2*(logScale a (u+p*D) (v+q*D)-logScale a u v))
  let G := 1+2*D*Thin.slope k v p q-56*R^2
  have hG : |G-1| ≤ 10*R+56*R^2 := by
    have h0 : |Thin.slope k v p q| ≤ 5/(1-a) := (distortion (t:=v) g.ha g.lt hu bp bq).2.2.1
    have eq : 10*R = 2*D*(5/(1-a)) := by unfold R; ring
    unfold G
    rw [eq,abs_le]
    constructor <;> linarith only [sq_nonneg R,
      mul_le_mul_of_nonneg_left (abs_le.mp h0).1 dp.le,
      mul_le_mul_of_nonneg_left (abs_le.mp h0).2 dp.le]
  obtain ⟨minor,err⟩ : G ≤ f ∧ f-G ≤ 312*R^2 :=
    minorant (t:=v) g.ha g.lt bp bq dp size path
  have band : |G-1| ≤ 1/65536 := by
    linarith only [hG,small,pow_le_pow_left₀ rp small 2]
  have rel : f-G ≤ cost*h^2*f := by
    have half : 312/313 ≤ f := by linarith [minor,(abs_le.mp band).1]
    unfold cost
    linarith only [err,pow_le_pow_left₀ rp rs 2,
      mul_le_mul_of_nonneg_left half (sq_nonneg h)]
  have eq : 1-B*(L/2)-e/2-56*R^2+B*y+e*t = G := by
    unfold G B e Thin.slope first p q D
    simp only [div_eq_mul_inv]
    field_simp
    ring
  have ew : weight a H x (l+y) t = X^2*f := by
    unfold weight X speed f
    rw [endu,endv,show H*(1/2-1) = u by unfold u; ring,two_mul (logScale _ _ _ - _),exp_add,exp_sub]
    unfold v
    field_simp
  dsimp only
  rw [eq,ew]
  refine ⟨band,mul_le_mul_of_nonneg_left minor (sq_nonneg X),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left rel (sq_nonneg X)]
  · have u2 : f ≤ 101/100 := by linarith [(abs_le.mp band).2,pow_le_pow_left₀ rp small 2]
    linarith only [mul_le_mul_of_nonneg_left u2 (sq_nonneg X)]

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.approximate
