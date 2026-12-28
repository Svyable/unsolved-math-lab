import EccentricPolyaTensor
noncomputable section
namespace EccentricPolya.Box
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 2400000

abbrev Field := ℝ → ℝ → ℝ
def strip (a b : ℝ) := Icc a b ×ˢ Icc (0:ℝ) 1
def density (W U P V : Field) (x : ℝ) := row (W x) (U x) (P x) (V x)
def energy (a b : ℝ) (W U P V : Field) := ∫ x in a..b, density W U P V x

def Joint (a b : ℝ) (P : Field) :=
  AEStronglyMeasurable P.uncurry (volume.restrict (Ioc a b ×ˢ Icc (0:ℝ) 1))

/-- Horizontal H¹ slices, classical vertical slices and the actual
iterated energy integral. Artificial vertical cuts have zero trace. -/
structure Test (a b : ℝ) (W U P V : Field) : Prop where
  cu : ContinuousOn U.uncurry (strip a b)
  dx : ∀ t ∈ Icc (0:ℝ) 1, Sobolev a b (fun x => U x t) (fun x => P x t)
  dy : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (U x) (V x t) t
  cp : ∀ x ∈ Icc a b, ContinuousOn (P x) (Icc 0 1)
  cv : ∀ x ∈ Icc a b, ContinuousOn (V x) (Icc 0 1)
  ends : ∀ t, U a t = 0 ∧ U b t = 0
  int : IntervalIntegrable (density W U P V) volume a b
  mp : Joint a b P
  mv : Joint a b V

/-- A strict negative subspace. Each coefficient vector has its own
derivative witnesses. The synthesis of the functions is linear. -/
def HasSpace (a b : ℝ) (W : Field) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_fi : Fintype ι) (_ : Fintype.card ι = n)
    (U : (ι → ℝ) → Field),
    (∀ z y (c : ℝ) x t, U (z+c • y) x t = U z x t + c*U y x t) ∧
    ∀ z, ∃ P V, Test a b W (U z) P V ∧ energy a b W (U z) P V ≤ 0 ∧
      (z ≠ 0 → energy a b W (U z) P V < 0)

variable {a b : ℝ} {W U P V : Field} {n : ℕ}

theorem continuousIntegral (ab : a ≤ b) (c : ContinuousOn U.uncurry (strip a b)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..1, U x t) (Icc a b) := by
  let f x t := U (projIcc a b ab x) (projIcc (0:ℝ) 1 zero_le_one t)
  have cf : Continuous f.uncurry := c.comp_continuous
    ((continuous_subtype_val.comp ((show Continuous (projIcc a b ab) from continuous_projIcc).comp continuous_fst)).prodMk
      (continuous_subtype_val.comp ((show Continuous (projIcc (0:ℝ) 1 zero_le_one) from continuous_projIcc).comp continuous_snd)))
    (fun p => ⟨(projIcc a b ab p.1).property,(projIcc (0:ℝ) 1 zero_le_one p.2).property⟩)
  apply (continuous_parametric_intervalIntegral_of_continuous' cf 0 1 (μ:=volume)).continuousOn.congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp [f,projIcc_of_mem _ hx,projIcc_of_mem _ ht]

theorem sectionC (c : ContinuousOn U.uncurry (strip a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (U x) (Icc 0 1) :=
  c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)

theorem increase {F : Field} (ab : a ≤ b) (cf : ContinuousOn F.uncurry (strip a b))
    (cw : ContinuousOn W.uncurry (strip a b)) (le : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) 1, F x t ≤ W x t)
    (h : HasSpace a b F n) : HasSpace a b W n := by
  obtain ⟨ι,fi,card,Z,lin,hZ⟩ := h
  refine ⟨ι,fi,card,Z,lin,?_⟩
  intro z
  obtain ⟨p,v,d,nn,lt⟩ := hZ z
  let R x t := (W x t-F x t)*Z z x t^2
  have cr : ContinuousOn R.uncurry (strip a b) := (cw.sub cf).mul (d.cu.pow 2)
  let G x := ∫ t in (0:ℝ)..1, R x t
  have ig := (continuousIntegral ab cr).intervalIntegrable_of_Icc ab (μ:=volume)
  have eq : EqOn (density W (Z z) p v) (fun x => density F (Z z) p v x - G x) (Icc a b) := by
    intro x hx
    have i : IntervalIntegrable (fun t => p x t^2+v x t^2-F x t*Z z x t^2) volume 0 1 :=
      ((((d.cp x hx).pow 2).add ((d.cv x hx).pow 2)).sub ((sectionC cf hx).mul
        ((sectionC d.cu hx).pow 2))).intervalIntegrable_of_Icc zero_le_one
    dsimp only [density,row,G]
    rw [← intervalIntegral.integral_sub i ((sectionC cr hx).intervalIntegrable_of_Icc zero_le_one)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [R]; ring
  have j : IntervalIntegrable (density W (Z z) p v) volume a b :=
    (d.int.sub ig).congr_uIoo (by rw [uIoo_of_le ab]; exact eq.symm.mono Ioo_subset_Icc_self)
  have e : energy a b W (Z z) p v ≤ energy a b F (Z z) p v := by
    apply integral_mono_on ab j d.int
    intro x hx
    rw [eq hx]
    exact sub_le_self _ (intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      mul_nonneg (sub_nonneg.mpr (le x hx t ht)) (sq_nonneg _))
  exact ⟨p,v,⟨d.cu,d.dx,d.dy,d.cp,d.cv,d.ends,j,d.mp,d.mv⟩,e.trans nn,fun ne => e.trans_lt (lt ne)⟩

end EccentricPolya.Box
#print axioms EccentricPolya.Box.increase
