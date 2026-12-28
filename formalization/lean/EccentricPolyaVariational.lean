import EccentricPolyaRing
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {d r x : ℝ}
namespace Coordinates
variable (c : Coordinates d r)

/-- ACL form domain in conformal coordinates. A representative has
absolutely continuous slices almost everywhere, periodic angular traces,
finite mass and finite Dirichlet integral. No radial trace condition. -/
structure H1 (U P V : Box.Field) : Prop where
  meas : AEStronglyMeasurable U.uncurry (MeasureTheory.volume.restrict (strip 0 c.T))
  along : ∀ᵐ t ∂MeasureTheory.volume.restrict (Icc (0:ℝ) 1),
    U 0 t = U c.T t ∧ Shoot.Sobolev 0 c.T (fun y => U y t) (fun y => P y t)
  across : ∀ᵐ y ∂MeasureTheory.volume.restrict (Icc 0 c.T),
    Shoot.Sobolev 0 1 (U y) (V y) ∧
    IntervalIntegrable (fun t => P y t^2+V y t^2) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (fun t => c.jac y t*U y t^2) MeasureTheory.volume 0 1
  mp : Joint 0 c.T P
  mv : Joint 0 c.T V
  kinetic : IntervalIntegrable (fun y => ∫ t in (0:ℝ)..1, P y t^2+V y t^2)
    MeasureTheory.volume 0 c.T
  mass : IntervalIntegrable (fun y => ∫ t in (0:ℝ)..1, c.jac y t*U y t^2)
    MeasureTheory.volume 0 c.T

theorem inH1 {U P V : Box.Field} (a : c.Admissible U P V) : c.H1 U P V := by
  refine ⟨a.continuous.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc),
    ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => ⟨a.periodic t ht,a.along t ht⟩),
    ae_restrict_of_forall_mem measurableSet_Icc ?_,a.mp,a.mv,a.kinetic,a.mass⟩
  intro y hy
  refine ⟨a.across y hy,a.rows y hy,?_⟩
  have j : ContinuousOn (c.jac y) (Icc 0 1) := by
    apply (sectionC (weightC (x:=1) (a:=c.a) (H:=c.H)
      ⟨c.ha,c.lt,c.hp,one_pos⟩ 0 c.T) hy).congr
    intro t ht
    simpa [jac] using (metric (x:=1) ⟨c.ha,c.lt,c.hp,one_pos⟩ c.sign y t ht).2.2.2
  exact (j.mul ((sectionC a.continuous hy).pow 2)).intervalIntegrable_of_Icc zero_le_one

def TrialDimension (x : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_fi : Fintype ι) (_ : Fintype.card ι = n)
    (F : (ι → ℝ) →ₗ[ℝ] (domain d r → ℝ)), Function.Injective F ∧
    ∀ z, ∃ U P V, c.H1 U P V ∧
      (∀ p (hp : p ∈ patch c.T), F z ⟨c.map p,c.chart.mapsTo hp⟩ = U p.1 p.2) ∧
      (z ≠ 0 → c.rayleigh x U P V < 0)

def neumannIndex (x : ℝ) : ℕ∞ := ⨆ n : ℕ, ⨆ _ : c.TrialDimension x n, (n : ℕ∞)

theorem interior {U P V : Box.Field} (zero : ∀ p ∈ patch c.T, U p.1 p.2 = 0) :
    0 ≤ c.rayleigh x U P V := by
  let F y t := ((P y t^2+V y t^2)/c.jac y t-x^2*U y t^2)*c.jac y t
  let G y t := ((P y t^2+V y t^2)/c.jac y t)*c.jac y t
  have eq : (∫ y in (0:ℝ)..c.T, ∫ t in (0:ℝ)..1, F y t) =
      ∫ y in (0:ℝ)..c.T, ∫ t in (0:ℝ)..1, G y t := by
    apply integral_congr_Ioo_of_le c.tp.le
    intro y hy
    apply integral_congr_Ioo_of_le zero_le_one
    intro t ht
    have e : U y t = 0 := zero (y,t) ⟨⟨hy.1,hy.2.le⟩,ht⟩
    simp [F,G,e]
  refine le_of_le_of_eq ?_ eq.symm
  exact intervalIntegral.integral_nonneg c.tp.le (fun y _ =>
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => by unfold G jac; positivity))

theorem injectTrials {n : ℕ} (h : c.Negative x n) : c.TrialDimension x n := by
  obtain ⟨ι,fi,card,f,lin,neg⟩ := h
  have f0 (p : ℂ) : f 0 p = 0 := by
    have e := lin 0 0 1 p
    simp at e
    exact e
  let F : (ι → ℝ) →ₗ[ℝ] (domain d r → ℝ) := {
    toFun z p := f z p.val
    map_add' := by intro z w; funext p; simpa using lin z w 1 p.val
    map_smul' := by intro k w; funext p; simpa [f0] using lin 0 w k p.val }
  refine ⟨ι,fi,card,F,?_,?_⟩
  · intro z w eq
    by_contra ne
    obtain ⟨U,P,V,rep,_,lt⟩ := neg (z-w)
    have zero : F (z-w) = 0 := by rw [map_sub,eq,sub_self]
    apply (lt (sub_ne_zero.mpr ne)).not_ge
    apply c.interior
    intro p hp
    rw [← rep p hp]
    exact congrFun zero ⟨_,c.chart.mapsTo hp⟩
  intro z
  obtain ⟨U,P,V,rep,a,lt⟩ := neg z
  exact ⟨U,P,V,c.inH1 a,rep,lt⟩

end Coordinates

/-- Strict variational count in the planar annulus, with an injective
linear synthesis on its physical points. -/
theorem neumannSurplus (hr : 0 < r) (inside : |d| < 1-r)
    (thin : 1-r ≤ 1/8796093022208) (freq : 1 ≤ 8*(1-r)*x)
    (upper : 2048*43910096366862336*(1-r)^3*x ≤ 1) :
    Nonempty (Coordinates d r) ∧ ∀ c : Coordinates d r,
      ∃ n : ℕ, c.TrialDimension x n ∧ (n:ℕ∞) ≤ c.neumannIndex x ∧
        (1-r^2)*x^2+x/1024 ≤ 4*(n:ℝ) := by
  obtain ⟨ex,h⟩ := thinRing hr inside thin freq upper
  refine ⟨ex,?_⟩
  intro c
  obtain ⟨n,neg,_,le⟩ := h c
  have tr := c.injectTrials neg
  exact ⟨n,tr,le_iSup_of_le n (le_iSup_of_le tr le_rfl),le⟩

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.Coordinates.inH1
#print axioms EccentricPolya.Ring.Coordinates.injectTrials
#print axioms EccentricPolya.Ring.neumannSurplus
