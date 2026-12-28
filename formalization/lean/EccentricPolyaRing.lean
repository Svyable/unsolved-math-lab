import EccentricPolyaAtlas
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {d r x : ℝ}

namespace Coordinates
variable (c : Coordinates d r)

/-- Periodic chart trials. No condition on the traces at t=0 or t=1.
The regular slice class suffices for a lower bound on the full index. -/
structure Admissible (U P V : Box.Field) : Prop where
  periodic : ∀ t ∈ Icc (0:ℝ) 1, U 0 t = U c.T t
  continuous : ContinuousOn U.uncurry (strip 0 c.T)
  along : ∀ t ∈ Icc (0:ℝ) 1, Shoot.Sobolev 0 c.T (fun y => U y t) (fun y => P y t)
  across : ∀ y ∈ Icc 0 c.T, Shoot.Sobolev 0 1 (U y) (V y)
  rows : ∀ y ∈ Icc 0 c.T, IntervalIntegrable (fun t => P y t^2+V y t^2)
    MeasureTheory.volume 0 1
  mp : Joint 0 c.T P
  mv : Joint 0 c.T V
  kinetic : IntervalIntegrable (fun y => ∫ t in (0:ℝ)..1, P y t^2+V y t^2)
    MeasureTheory.volume 0 c.T
  mass : IntervalIntegrable (fun y => ∫ t in (0:ℝ)..1, c.jac y t*U y t^2)
    MeasureTheory.volume 0 c.T

/-- The strict Neumann variational count, restricted to regular slice
trials. Dimension is counted in the coefficient space. -/
def Negative (x : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_fi : Fintype ι) (_ : Fintype.card ι = n)
    (f : (ι → ℝ) → ℂ → ℝ), (∀ z w (k : ℝ) p, f (z+k • w) p = f z p + k*f w p) ∧
    ∀ z, ∃ U P V, c.Realizes (f z) U ∧ c.Admissible U P V ∧
      (z ≠ 0 → c.rayleigh x U P V < 0)

def count (x : ℝ) : ℕ∞ := ⨆ n : ℕ, ⨆ _ : c.Negative x n, (n : ℕ∞)

theorem admissible {U P V : Box.Field} (xp : 0 < x)
    (h : Test 0 c.T (weight c.a c.H x) U P V) : c.Admissible U P V := by
  have g : Chart c.a c.H x := ⟨c.ha,c.lt,c.hp,xp⟩
  have J : EqOn c.jac.uncurry (weight c.a c.H 1).uncurry (strip 0 c.T) := by
    intro p hp
    simpa [jac,Function.uncurry] using
      (metric (x:=1) ⟨c.ha,c.lt,c.hp,one_pos⟩ c.sign p.1 p.2 hp.2).2.2.2
  have cj := (weightC (x:=1) (a:=c.a) (H:=c.H) ⟨c.ha,c.lt,c.hp,one_pos⟩ 0 c.T).congr J
  have i y (hy : y ∈ Icc 0 c.T) : IntervalIntegrable (fun t => P y t^2+V y t^2)
      MeasureTheory.volume 0 1 :=
    (((h.cp y hy).pow 2).add ((h.cv y hy).pow 2)).intervalIntegrable_of_Icc zero_le_one
  refine ⟨fun t _ => (h.ends t).1.trans (h.ends t).2.symm,h.cu,h.dx,?_,i,h.mp,h.mv,?_,?_⟩
  · intro y hy
    have dv := h.cv y hy
    have du := h.dy y hy
    refine ⟨dv.intervalIntegrable_of_Icc zero_le_one,(dv.pow 2).intervalIntegrable_of_Icc zero_le_one,
      sectionC h.cu hy,?_⟩
    intro t ht
    rw [integral_eq_sub_of_hasDerivAt (f:=U y)
      (fun v hv => du v (Icc_subset_Icc le_rfl ht.2 (by rwa [uIcc_of_le ht.1] at hv)))
      ((dv.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)]
    ring
  · let M y t := weight c.a c.H x y t * U y t^2
    have cm : ContinuousOn M.uncurry (strip 0 c.T) := (weightC g 0 c.T).mul (h.cu.pow 2)
    have im := (continuousIntegral c.tp.le cm).intervalIntegrable_of_Icc c.tp.le (μ:=MeasureTheory.volume)
    apply (h.int.add im).congr_uIoo
    rw [uIoo_of_le c.tp.le]
    intro y hy
    have hy' := Ioo_subset_Icc_self hy
    dsimp only [density,Shoot.row,M]
    rw [intervalIntegral.integral_sub (i y hy') ((sectionC cm hy').intervalIntegrable_of_Icc zero_le_one)]
    exact sub_add_cancel _ _
  · exact (continuousIntegral (U:=fun y t => c.jac y t*U y t^2) c.tp.le
      ((cj.mul (h.cu.pow 2)).congr (by intro p _; rfl))).intervalIntegrable_of_Icc c.tp.le

theorem transfer {n : ℕ} (xp : 0 < x) (h : HasSpace 0 c.T (weight c.a c.H x) n) :
    c.Negative x n := by
  obtain ⟨ι,fi,card,U,lin,test⟩ := h
  let inv := Function.invFunOn c.map (patch c.T)
  refine ⟨ι,fi,card,fun z p => U z (inv p).1 (inv p).2,fun z w k _ => lin z w k _ _,?_⟩
  intro z
  obtain ⟨P,V,d,_,lt⟩ := test z
  refine ⟨U z,P,V,?_,c.admissible xp d,by rw [c.energyEq xp]; exact lt⟩
  intro p hp
  have eq : inv (c.map p) = p := c.chart.injOn.leftInvOn_invFunOn hp
  dsimp only
  rw [eq]

end Coordinates

/-- A uniform lower bound at every frequency in the stated thin-ring
window. No gap parameter enters the window or the surplus. -/
theorem optimizedRing (hr : 0 < r) (inside : |d| < 1-r)
    (thin : 1-r ≤ 1/1100000000) (freq : 1 ≤ 8*(1-r)*x)
    (upper : 128*338540800*(1-r)^3*x ≤ 1) :
    Nonempty (Coordinates d r) ∧ ∀ c : Coordinates d r,
      ∃ n : ℕ, c.Negative x n ∧ (n:ℕ∞) ≤ c.count x ∧
        (1-r^2)*x^2+x/512 ≤ 4*(n:ℝ) := by
  refine ⟨coordinates hr inside,?_⟩
  intro c
  have hp := (abs_nonneg d).trans_lt inside
  have xp : 0 < x := pos_of_mul_pos_right (by linarith only [freq] : 0 < 8*(1-r)*x)
    (by positivity)
  have g : Small c.a c.H x (1-r) :=
    ⟨⟨c.ha,c.lt,c.hp,xp⟩,hp,thin,c.gap (by linarith),freq⟩
  obtain ⟨n,h,le⟩ := surplus g c.tp c.wrap hr c.id upper
  have neg := c.transfer xp h
  exact ⟨n,neg,le_iSup_of_le n (le_iSup_of_le neg le_rfl),le⟩

theorem thinRing (hr : 0 < r) (inside : |d| < 1-r)
    (thin : 1-r ≤ 1/8796093022208) (freq : 1 ≤ 8*(1-r)*x)
    (upper : 2048*43910096366862336*(1-r)^3*x ≤ 1) :
    Nonempty (Coordinates d r) ∧ ∀ c : Coordinates d r,
      ∃ n : ℕ, c.Negative x n ∧ (n:ℕ∞) ≤ c.count x ∧
        (1-r^2)*x^2+x/1024 ≤ 4*(n:ℝ) := by
  have h := (abs_nonneg d).trans_lt inside
  have xp : 0 < x := pos_of_mul_pos_right (by linarith only [freq] : 0 < 8*(1-r)*x)
    (by positivity)
  obtain ⟨ex,main⟩ := optimizedRing hr inside (by linarith) freq (by linarith only [upper])
  refine ⟨ex,?_⟩
  intro c
  obtain ⟨n,neg,le,b⟩ := main c
  exact ⟨n,neg,le,by linarith only [b,xp]⟩

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.Coordinates.admissible
#print axioms EccentricPolya.Ring.Coordinates.transfer
#print axioms EccentricPolya.Ring.thinRing
#print axioms EccentricPolya.Ring.optimizedRing
