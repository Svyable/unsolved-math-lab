import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import EccentricPolyaCell
import EccentricPolyaGlue
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {a H x h l L : ℝ}
def factor (h x : ℝ) := 1-cost*h^2+1/(32*h*x)
def bill (a H x h l r : ℝ) :=
  factor h x*(∫ y in l..r, bulk (weight a H x) y)-(∫ y in l..r, edge a H x y)/184

theorem emptySpace (l r : ℝ) (W : Field) : HasSpace l r W 0 := by
  refine ⟨Fin 0,inferInstance,by simp,fun _ _ _ => 0,by intros; ring,?_⟩
  intro z
  refine ⟨fun _ _ => 0, fun _ _ => 0,⟨continuousOn_const,?_,fun _ _ t _ =>
    hasDerivAt_const t _,fun _ _ => continuousOn_const,fun _ _ => continuousOn_const,
    fun _ => ⟨rfl,rfl⟩,?_,aestronglyMeasurable_const,aestronglyMeasurable_const⟩,?_,fun ne => (ne (Subsingleton.elim _ _)).elim⟩
  · simp [Shoot.Sobolev,continuousOn_const,intervalIntegrable_const]
  · unfold density Shoot.row; simp [intervalIntegrable_const]
  · simp [energy,density,Shoot.row]

theorem affineIntegral {l L A B e X : ℝ} :
    (∫ y in l..l+L, X^2*(A+B*(y-l)+e/2)) = (A+B*L/2+e/2)*L*X^2 := by
  have c : Continuous (fun y : ℝ => X^2*(A+B*(y-l)+e/2)) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (f:=fun y => X^2*((A+e/2-B*l)*y+B*y^2/2))
    _ (c.intervalIntegrable _ _)]
  · ring
  intro y _
  convert ((((hasDerivAt_id' y).const_mul (A+e/2-B*l)).add
    ((((hasDerivAt_id' y).pow 2).const_mul B).div_const 2)).const_mul (X^2)) using 1
  all_goals first | rfl | ring

theorem pay (g : Small a H x h) (l : ℝ) (len : 512 ≤ L) (cap : L ≤ 520) :
    ∃ n, HasSpace l (l+L) (weight a H x) n ∧ bill a H x h l (l+L) ≤ 4*(n:ℝ) := by
  let X := speed a H x (l+L/2) (1/2)
  let W := weight a H x
  have xp : 0 < X := mul_pos (mul_pos g.xp g.hp) (exp_pos _)
  have lp : 0 < L := by linarith
  have endp : l ≤ l+L := by linarith
  have cw := weightC g.toChart l (l+L)
  obtain ⟨A,B,e,hg⟩ := approximate g l len cap
  have atY y (hy : y ∈ Icc l (l+L)) t (ht : t ∈ Icc (0:ℝ) 1) :
      let G := A+B*(y-l)+e*t
      |G-1| ≤ 1/65536 ∧ X^2*G ≤ W y t ∧ W y t-X^2*G ≤ cost*h^2*W y t ∧ W y t ≤ 101/100*X^2 := by
    simpa [X,W] using hg (y-l) ⟨by linarith [hy.1],by linarith [hy.2]⟩ t ht
  have edgeBound : L*(99*X/100) ≤ ∫ y in l..l+L, edge a H x y := by
    have j := integral_mono_on endp (intervalIntegrable_const (c:=99*X/100) (μ:=MeasureTheory.volume))
      ((edgeC g.toChart).intervalIntegrable _ _) (by
        intro y hy
        obtain ⟨bd,lo,_⟩ := atY y hy 1 (right_mem_Icc.mpr zero_le_one)
        have cmp : (99*X/100)^2 ≤ edge a H x y ^ 2 := by
          change _ ≤ W y 1
          linarith only [lo,mul_le_mul_of_nonneg_left (abs_le.mp bd).1 (sq_nonneg X),sq_nonneg X]
        exact le_of_sq_le_sq cmp (mul_pos (mul_pos g.xp g.hp) (exp_pos _)).le)
    rw [intervalIntegral.integral_const,smul_eq_mul] at j
    linarith only [j]
  have ib := bulkInt g.toChart endp
  let V := ∫ y in l..l+L, bulk W y
  have i y (hy : y ∈ Icc l (l+L)) : IntervalIntegrable (W y) MeasureTheory.volume 0 1 :=
    (sectionC cw hy).intervalIntegrable_of_Icc zero_le_one
  have pi8 : 8/3 ≤ π := by
    have z := one_sub_sq_div_two_le_cos (x:=π/2)
    rw [cos_pi_div_two] at z
    by_contra! bad
    linarith only [z,pow_le_pow_left₀ pi_pos.le bad.le 2]
  have size : V ≤ L*(2/5*X^2) := by
    have j := integral_mono_on endp ib (intervalIntegrable_const (c:=2/5*X^2)) (by
      intro y hy
      unfold bulk
      rw [div_le_iff₀ pi_pos]
      have bound := integral_mono_on zero_le_one (i y hy) (intervalIntegrable_const (c:=101/100*X^2))
        (fun t ht => (atY y hy t ht).2.2.2)
      rw [intervalIntegral.integral_const,smul_eq_mul] at bound
      exact bound.trans (by linarith only [mul_le_mul_of_nonneg_left pi8 (sq_nonneg X),sq_nonneg X]))
    rw [intervalIntegral.integral_const,smul_eq_mul] at j
    unfold V W; linarith only [j]
  have hx : 0 < 32*h*x := by linarith [g.freq]
  have charge : 1/(32*h*x)*V ≤ L*X/10 := by
    rw [one_div,inv_mul_le_iff₀ hx]
    linarith only [size,mul_le_mul_of_nonneg_left (show X ≤ 8*h*x from peak g (l+L/2))
      (show 0 ≤ L*X by positivity)]
  rcases lt_or_ge X (1/96) with tiny|keep
  · refine ⟨0,emptySpace _ _ _,?_⟩
    have vp : 0 ≤ V := intervalIntegral.integral_nonneg endp (fun y _ =>
      div_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)) pi_pos.le)
    have tax : 1/(32*h*x)*V ≤ 1/4*V :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mpr (by linarith [g.freq])) vp
    have c : 0 ≤ cost*h^2*V := by unfold cost; positivity
    unfold bill factor
    change (1-cost*h^2+1/(32*h*x))*V-_ ≤ _
    push_cast
    linarith only [c,tax,edgeBound,size,
      mul_le_mul_of_nonneg_left tiny.le (show 0 ≤ L*X by positivity),mul_pos lp xp]
  have span : 16/3 ≤ L*X := by
    linarith only [mul_le_mul_of_nonneg_right len xp.le,keep]
  obtain ⟨n,N,gain⟩ := shortMixed xp len span cw
    (A:=A) (B:=B) (e:=e) (fun y hy t ht => (hg y hy t ht).1)
    (fun y hy t ht => (hg y hy t ht).2.1)
  refine ⟨n,N,?_⟩
  have area : (1-cost*h^2)*V ≤ (A+B*L/2+e/2)*L*X^2/π := by
    have j := integral_mono_on endp (ib.const_mul (1-cost*h^2))
      (show IntervalIntegrable (fun y => X^2*(A+B*(y-l)+e/2)/π) MeasureTheory.volume l (l+L)
        from (show Continuous (fun y : ℝ => X^2*(A+B*(y-l)+e/2)/π) by fun_prop).intervalIntegrable _ _)
      (by
        intro y hy
        simp only [bulk,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ pi_pos.le
        rw [← intervalIntegral.integral_const_mul]
        have c : Continuous (fun t : ℝ => X^2*(A+B*(y-l)+e*t)) := by fun_prop
        have u := integral_mono_on zero_le_one ((i y hy).const_mul (1-cost*h^2))
          (c.intervalIntegrable _ _) (fun t ht => by linarith only [(atY y hy t ht).2.2.1])
        rw [integral_eq_sub_of_hasDerivAt (f:=fun t => X^2*((A+B*(y-l))*t+e*t^2/2))
          _ (c.intervalIntegrable _ _)] at u
        · exact u.trans (le_of_eq (by ring))
        intro t _
        convert ((((hasDerivAt_id' t).const_mul (A+B*(y-l))).add
          ((((hasDerivAt_id' t).pow 2).const_mul e).div_const 2)).const_mul (X^2)) using 1
        all_goals first | rfl | ring)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,affineIntegral] at j
    exact j
  unfold bill factor
  change (1-cost*h^2+1/(32*h*x))*V-_ ≤ _
  linarith only [area,charge,gain,edgeBound,mul_pos lp xp]

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.pay
