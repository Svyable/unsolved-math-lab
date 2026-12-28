import EccentricPolyaDiskRank
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory Disk
set_option maxHeartbeats 3200000
variable {d r t C : ℝ} {k : ℕ}


/-- Analytic restriction inequality for a finite family. Inner sectors
above the centrifugal threshold may be dropped. No rank or injectivity
assumption is made on either restriction. -/
def Restricts (c : Coordinates d r) (t : ℝ) : Prop :=
  ∀ f : ∀ i, Channel (Coeff t) (order t i),
    ∃ (F : Coeff t →ₗ[ℝ] (domain d r → ℝ))
      (g : ∀ j, Channel (Coeff t) (order (r*t) j)),
    ∀ z, ∃ U P V, c.H1 U P V ∧
      (∀ p (hp : p ∈ patch c.T), F z ⟨c.map p,c.chart.mapsTo hp⟩ = U p.1 p.2) ∧
      c.rayleigh t U P V + ∑ j, (g j).q (r*t) z ≤ ∑ i, (f i).q t z

theorem restrictionRank (c : Coordinates d r) (split : Restricts c t) :
    (Disk.count t : ℕ∞) ≤ c.neumannIndex t + Disk.count (r*t) := by
  classical
  obtain ⟨f,neg⟩ := fullSpace t
  obtain ⟨F,g,h⟩ := split f
  obtain ⟨J,inst,L,size,nonneg⟩ := joint (order (r*t)) g (r*t)
  rw [sumModes] at size
  let n := Module.finrank ℝ (LinearMap.ker L)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] LinearMap.ker L :=
    LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun ℝ)
  let A := (LinearMap.ker L).subtype.comp e.toLinearMap
  have test (z : Fin n → ℝ) : ∃ U P V, c.H1 U P V ∧
      (∀ p (hp : p ∈ patch c.T), F (A z) ⟨c.map p,c.chart.mapsTo hp⟩ = U p.1 p.2) ∧
      (z ≠ 0 → c.rayleigh t U P V < 0) := by
    obtain ⟨U,P,V,h1,rep,w⟩ := h (A z)
    refine ⟨U,P,V,h1,rep,fun nz => ?_⟩
    have ne : A z ≠ 0 := by
      intro eq
      exact nz (e.injective (by rw [map_zero]; exact Subtype.ext eq))
    exact lt_of_le_of_lt (le_add_of_nonneg_right (nonneg (A z) (e z).property))
      (w.trans_lt (neg _ ne))
  have tr : c.TrialDimension t n := by
    refine ⟨Fin n,inferInstance,Fintype.card_fin _,F.comp A,?_,test⟩
    intro z w eq
    by_contra ne
    obtain ⟨U,P,V,_,rep,bad⟩ := test (z-w)
    apply (bad (sub_ne_zero.mpr ne)).not_ge
    apply c.interior
    intro p hp
    rw [← rep p hp,map_sub,map_sub]
    change F (A z) = F (A w) at eq
    rw [eq,sub_self]; rfl
  have lo : (n:ℕ∞) ≤ c.neumannIndex t := le_iSup_of_le n (le_iSup_of_le tr le_rfl)
  have cap : Disk.count t ≤ n + Disk.count (r*t) := by
    have rk := L.finrank_range_add_finrank_ker
    have rg := L.range.finrank_le
    rw [dimCoeff] at rk
    rw [Module.finrank_pi] at rg
    unfold n
    omega
  apply (ENat.natCast_le_natCast.mpr cap).trans
  rw [Nat.cast_add]
  exact add_le_add_left lo _

theorem diskCutOfRestriction (c : Coordinates d r)
    (split : ∀ t : ℝ, 1 < t → Restricts c t) : DiskCut c := by
  intro t tp
  rcases le_or_gt t 1 with sm|big
  · rw [firstBand tp sm]
    have tr := c.injectTrials (c.constantMode tp)
    have lo : ((1:ℕ):ℕ∞) ≤ c.neumannIndex t := le_iSup_of_le 1 (le_iSup_of_le tr le_rfl)
    exact lo.trans (le_add_of_nonneg_right (by exact bot_le))
  exact restrictionRank c (split t big)

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.restrictionRank
#print axioms EccentricPolya.Ring.diskCutOfRestriction
