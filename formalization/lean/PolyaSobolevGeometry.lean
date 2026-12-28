import PolyaPlaneDomain
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.PathConnected

/-!
# Eccentric planar drum connectedness

A fixed intermediate circle around the hole lies entirely in the outer disk.
Every point is joined to this circle by its own radial segment, including
points closer to the hole than the intermediate circle. Thus connectedness
does not depend on a concentricity or uniform-clearance assumption.
-/

noncomputable section
set_option maxHeartbeats 5000000
open Set Metric TopologicalSpace Complex
open scoped Convex
namespace EccentricPolya.SobolevTransverse

private theorem circleInside (d r ρ : ℝ) (hρ : r<ρ) (hfit : |d|+ρ<1) :
    Metric.sphere (d:ℂ) ρ ⊆ DiskMoments.drum d r := by
  intro z hz
  change dist z (d:ℂ) = ρ at hz
  constructor
  · change dist z 0 < 1
    have h := dist_triangle z (d:ℂ) 0
    have hc : dist (d:ℂ) 0 = |d| := by simp [dist_eq_norm,Real.norm_eq_abs]
    rw [hc,hz] at h
    linarith
  · change ¬ dist z (d:ℂ) ≤ r
    rw [hz]
    exact not_le_of_gt hρ

private theorem radialJoin (d r ρ : ℝ) (hr : 0 < r) (hρ : r<ρ)
    (hfit : |d|+ρ<1) {x : ℂ} (hx : x ∈ DiskMoments.drum d r) :
    ∃ y ∈ Metric.sphere (d:ℂ) ρ, JoinedIn (DiskMoments.drum d r) x y := by
  let w := x-(d:ℂ)
  let D := ‖w‖
  have hD : r < D := by
    have hn : ¬ dist x (d:ℂ) ≤ r := hx.2
    rw [dist_eq_norm] at hn
    exact lt_of_not_ge hn
  have hD0 : 0 < D := hr.trans hD
  let α := ρ/D
  have hα : 0 < α := div_pos (hr.trans hρ) hD0
  let y := (d:ℂ)+α • w
  have hy : y ∈ Metric.sphere (d:ℂ) ρ := by
    change dist y (d:ℂ) = ρ
    rw [dist_eq_norm]
    dsimp [y]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hα]
    change (ρ/D)*D = ρ
    exact div_mul_cancel₀ _ hD0.ne'
  refine ⟨y,hy,JoinedIn.of_segment_subset ?_⟩
  have hy' := circleInside d r ρ hρ hfit hy
  intro z hz
  refine ⟨(convex_ball (0:ℂ) 1).segment_subset hx.1 hy'.1 hz,?_⟩
  rcases hz with ⟨a,b,ha,hb,hab,rfl⟩
  change ¬ dist (a • x+b • y) (d:ℂ) ≤ r
  rw [dist_eq_norm]
  have he : a • x+b • y-(d:ℂ) = (a+b*α) • w := by
    dsimp [y,w]
    simp only [Complex.real_smul]
    push_cast
    have h : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
    linear_combination h*(d:ℂ)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ a+b*α)]
  change ¬ (a+b*α)*D ≤ r
  have hαD : α*D=ρ := div_mul_cancel₀ _ hD0.ne'
  have hsum : (a+b*α)*D = a*D+b*ρ := by rw [add_mul,mul_assoc,hαD]
  rw [hsum]
  have hmin : r < min D ρ := lt_min hD hρ
  have hcombine : min D ρ ≤ a*D+b*ρ := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left D ρ) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right D ρ) hb
    have hm : a*min D ρ+b*min D ρ = min D ρ := by rw [← add_mul,hab,one_mul]
    linarith
  exact not_le_of_gt (hmin.trans_le hcombine)

/-- Actual open eccentric drum is path-connected, no concentricity assumption. -/
theorem drumPathConnected (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    IsPathConnected (DiskMoments.drum d r) := by
  let ρ : ℝ := (r+1-|d|)/2
  have hρ : r<ρ := by dsimp [ρ]; linarith
  have hfitρ : |d|+ρ<1 := by dsimp [ρ]; linarith
  have hs : IsPathConnected (Metric.sphere (d:ℂ) ρ) :=
    isPathConnected_sphere (by simp) _ (hr.le.trans hρ.le)
  obtain ⟨b,hb⟩ := hs.nonempty
  have hsub := circleInside d r ρ hρ hfitρ
  refine ⟨b,hsub hb,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := radialJoin d r ρ hr hρ hfitρ hx
  exact ((hs.joinedIn b hb y hy).mono hsub).trans hxy.symm

/-- Actual donor-coordinate domain is connected. -/
theorem domainConnected (d r : ℝ) (hr : 0 < r) (hfit : |d|+r<1) :
    IsConnected (domain d r : Set (NeumannProduct.Point 2)) := by
  have he : (domain d r : Set (NeumannProduct.Point 2)) = repr '' DiskMoments.drum d r := by
    ext x
    constructor
    · intro hx
      exact ⟨repr.symm x,hx,repr.apply_symm_apply x⟩
    · rintro ⟨z,hz,rfl⟩
      change repr.symm (repr z) ∈ DiskMoments.drum d r
      simpa
  rw [he]
  exact ((drumPathConnected d r hr hfit).image repr.continuous).isConnected

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.drumPathConnected
#print axioms EccentricPolya.SobolevTransverse.domainConnected
