import PolyaSobolevGeometry
import NeumannProduct.LipschitzGeometry
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic

/-!
# Explicit Lipschitz graphs for both boundary circles

The clipped sphere profile is the mathematical construction in Mario Ullrich,
Lean-FunctionSpaces (Apache-2.0), pin 5eadda557e3db231987b9def755695b4a83a89d2,
Domains/Lipschitz/LocalLipschitzGraphs.lean. We derive it independently in
the He–Tang–Wang donor's orthogonal-coordinate chart interface. The inner
boundary is the complement of a CLOSED disk and uses the outward normal.
Strict clearance permits a separate local graph at each circle.
-/

noncomputable section
set_option maxHeartbeats 5000000
open Set Metric TopologicalSpace Complex
open scoped ComplexConjugate
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point tangent HasLipschitzBoundary)

private def profile (R s : ℝ) : ℝ := R-Real.sqrt (R^2-min s (R/2)^2)

private theorem profileAbs (R s t : ℝ) (hR : 0<R) (hs : 0≤s) (ht : 0≤t) :
    |profile R s-profile R t| ≤ |s-t| := by
  let u := min s (R/2)
  let v := min t (R/2)
  have hu : 0≤u := le_min hs (by positivity)
  have hv : 0≤v := le_min ht (by positivity)
  have hu' : u≤R/2 := min_le_right _ _
  have hv' : v≤R/2 := min_le_right _ _
  let a := Real.sqrt (R^2-u^2)
  let b := Real.sqrt (R^2-v^2)
  have ha2 : a^2=R^2-u^2 := Real.sq_sqrt (by nlinarith)
  have hb2 : b^2=R^2-v^2 := Real.sq_sqrt (by nlinarith)
  have ha : R/2≤a := Real.le_sqrt_of_sq_le (by nlinarith)
  have hb : R/2≤b := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsum : R≤a+b := by linarith
  have hsum0 : 0≤a+b := hR.le.trans hsum
  have huvs : 0≤u+v := add_nonneg hu hv
  have hab : |a-b| *(a+b)=|u-v| *(u+v) := by
    calc
      _ = |(a-b)*(a+b)| := by rw [abs_mul,abs_of_nonneg hsum0]
      _ = |-(u-v)*(u+v)| := by
        congr 1
        nlinarith [ha2,hb2]
      _ = _ := by rw [abs_mul,abs_neg,abs_of_nonneg huvs]
  have hle : |a-b| *R ≤ |u-v| *R :=
    (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans
      (hab.le.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)))
  have hdiff : |a-b|≤|u-v| := le_of_mul_le_mul_right hle hR
  have hmin : |u-v|≤|s-t| := by
    change |min s (R/2)-min t (R/2)|≤_
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp [abs_nonneg])
  change |(R-a)-(R-b)|≤_
  rw [show R-a-(R-b)=b-a by ring,abs_sub_comm]
  exact hdiff.trans hmin

private theorem profileLip {E : Type*} [SeminormedAddCommGroup E] (R : ℝ) (hR : 0<R) :
    LipschitzWith 1 (fun y : E => profile R ‖y‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro y y'
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
  exact (profileAbs R _ _ hR (norm_nonneg _) (norm_nonneg _)).trans
    (abs_norm_sub_norm_le y y')

private theorem profileZero (R : ℝ) (hR : 0<R) : profile R 0=0 := by
  unfold profile
  rw [min_eq_left (by positivity : 0≤R/2),zero_pow (by decide : 2≠0),sub_zero,
    Real.sqrt_sq hR.le,sub_self]

/-- Rotate an arbitrary unit vector to the positive vertical axis. -/
private theorem rotateUp (ν : Point 2) (hν : ‖ν‖=1) :
    ∃ e : Point 2 ≃ₗᵢ[ℝ] Point 2, e ν = repr Complex.I := by
  let z : ℂ := repr.symm ν
  have hz : ‖z‖=1 := (repr.symm.norm_map ν).trans hν
  let a : Circle := ⟨Complex.I*conj z, by
    exact mem_sphere_zero_iff_norm.2 (by simp [hz])⟩
  let e : Point 2 ≃ₗᵢ[ℝ] Point 2 :=
    repr.symm.trans ((rotation a).trans repr)
  refine ⟨e,?_⟩
  change repr (rotation a z) = repr Complex.I
  congr 1
  rw [rotation_apply]
  change (Complex.I*conj z)*z = Complex.I
  rw [mul_assoc,Complex.conj_mul',hz]
  simp

private theorem tangentNorm (y : Point 2) :
    ‖tangent (1:Fin 2) y‖ = |y (0:Fin 2)| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,sq_abs]
  have hu : (Finset.univ : Finset {j : Fin 2 // j ≠ 1}) = {⟨0,by decide⟩} := by decide
  rw [hu,Finset.sum_singleton]
  rfl

private theorem rotatedNormSq (y : Point 2) (q : ℝ) :
    ‖y-q • repr Complex.I‖^2 = (y (0:Fin 2))^2+(y (1:Fin 2)-q)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [Complex.orthonormalBasisOneI_repr_apply]

/-- Local inward-normal chart of the actual open ball. -/
private theorem localBall (c p : Point 2) (R : ℝ) (hR : 0<R)
    (hp : dist p c=R) :
    ∃ e : Point 2 ≃ₗᵢ[ℝ] Point 2,
      ∀ x ∈ Metric.ball p (R/2), x∈Metric.ball c R ↔
        profile R ‖tangent (1:Fin 2) (e (x-p))‖ < (e (x-p)) (1:Fin 2) := by
  let ν : Point 2 := R⁻¹ • (c-p)
  have hn : ‖ν‖=1 := by
    dsimp [ν]
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hR,← dist_eq_norm,dist_comm,hp]
    exact inv_mul_cancel₀ hR.ne'
  have hcp : c-p=R • ν := by
    dsimp [ν]
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  obtain ⟨e,he⟩ := rotateUp ν hn
  refine ⟨e,?_⟩
  intro x hx
  let y := e (x-p)
  have hxy : e (x-c)=y-R • repr Complex.I := by
    rw [show x-c=(x-p)-(c-p) by abel,hcp,map_sub,map_smul,he]
  have hdist : ‖x-c‖^2=(y 0)^2+(y 1-R)^2 := by
    rw [← e.norm_map (x-c),hxy,rotatedNormSq]
  have hy : ‖y‖<R/2 := by
    change dist x p<R/2 at hx
    rw [dist_eq_norm] at hx
    exact (e.norm_map (x-p)).symm ▸ hx
  have hs : |y 0|<R/2 := by
    exact (PiLp.norm_apply_le (p:=2) y 0).trans_lt hy
  have ht : |y 1|<R/2 := by
    exact (PiLp.norm_apply_le (p:=2) y 1).trans_lt hy
  have hRt : 0≤R-y 1 := by linarith [(abs_lt.mp ht).2]
  change dist x c<R ↔ profile R ‖tangent (1:Fin 2) y‖<y 1
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hR.le,hdist,tangentNorm,profile,
    min_eq_left hs.le,sq_abs,sub_lt_comm,Real.lt_sqrt hRt]
  constructor <;> intro h <;> nlinarith

/-- Local outward-normal chart of the complement of the CLOSED ball. -/
private theorem localExterior (c p : Point 2) (R : ℝ) (hR : 0<R)
    (hp : dist p c=R) :
    ∃ e : Point 2 ≃ₗᵢ[ℝ] Point 2,
      ∀ x ∈ Metric.ball p (R/2), x∉Metric.closedBall c R ↔
        -(profile R ‖tangent (1:Fin 2) (e (x-p))‖) < (e (x-p)) (1:Fin 2) := by
  let ν : Point 2 := R⁻¹ • (p-c)
  have hn : ‖ν‖=1 := by
    dsimp [ν]
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hR,← dist_eq_norm,hp]
    exact inv_mul_cancel₀ hR.ne'
  have hpc : p-c=R • ν := by
    dsimp [ν]
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  obtain ⟨e,he⟩ := rotateUp ν hn
  refine ⟨e,?_⟩
  intro x hx
  let y := e (x-p)
  have hxy : e (x-c)=y-(-R) • repr Complex.I := by
    rw [show x-c=(x-p)+(p-c) by abel,hpc,map_add,map_smul,he,neg_smul,sub_neg_eq_add]
  have hdist : ‖x-c‖^2=(y 0)^2+(y 1+R)^2 := by
    rw [← e.norm_map (x-c),hxy,rotatedNormSq,sub_neg_eq_add]
  have hy : ‖y‖<R/2 := by
    change dist x p<R/2 at hx
    rw [dist_eq_norm] at hx
    exact (e.norm_map (x-p)).symm ▸ hx
  have hs : |y 0|<R/2 := (PiLp.norm_apply_le (p:=2) y 0).trans_lt hy
  have ht : |y 1|<R/2 := (PiLp.norm_apply_le (p:=2) y 1).trans_lt hy
  have hRt : 0≤R+y 1 := by linarith [(abs_lt.mp ht).1]
  have hsR : |y 0|≤R := hs.le.trans (by linarith)
  have hs2 : (y 0)^2≤R^2 := by rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hR.le).mpr hsR
  have hsqrt : Real.sqrt (R^2-(y 0)^2)^2 = R^2-(y 0)^2 :=
    Real.sq_sqrt (sub_nonneg.mpr hs2)
  change ¬dist x c≤R ↔ -(profile R ‖tangent (1:Fin 2) y‖)<y 1
  rw [not_le,dist_eq_norm,← sq_lt_sq₀ hR.le (norm_nonneg _),hdist,tangentNorm,
    profile,min_eq_left hs.le,sq_abs]
  constructor
  · intro h
    have h' : Real.sqrt (R^2-(y 0)^2)<R+y 1 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) hRt).mp (by nlinarith)
    linarith
  · intro h
    have h' : Real.sqrt (R^2-(y 0)^2)<R+y 1 := by linarith
    nlinarith [(sq_lt_sq₀ (Real.sqrt_nonneg _) hRt).mpr h']

/-- The donor domain is precisely the open Euclidean ball minus the closed
Euclidean disk at the transported center. -/
theorem domain_eq_sdiff (d r : ℝ) :
    (domain d r : Set (Point 2)) =
      Metric.ball 0 1 \ Metric.closedBall (repr (d:ℂ)) r := by
  ext x
  change (repr.symm x∈Metric.ball (0:ℂ) 1 ∧
    repr.symm x∉Metric.closedBall (d:ℂ) r) ↔ _
  have h0 : dist (repr.symm x) 0=dist x 0 := by
    rw [dist_zero_right,dist_zero_right,repr.symm.norm_map]
  have hc : dist (repr.symm x) (d:ℂ)=dist x (repr (d:ℂ)) := by
    rw [← repr.dist_map,LinearIsometryEquiv.apply_symm_apply]
  simp only [Metric.mem_ball,Metric.mem_closedBall,mem_sdiff,h0,hc]

/-- Strict-clearance eccentric drum has the actual Lipschitz boundary in the
donor's required chart coordinates. -/
theorem domainLipschitzBoundary (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    HasLipschitzBoundary (domain d r : Set (Point 2)) := by
  rw [domain_eq_sdiff]
  let c := repr (d:ℂ)
  have hc : dist c 0=|d| := by simp [c,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
  let δ := 1-(|d|+r)
  have hδ : 0<δ := by dsimp [δ]; linarith
  intro p hp
  change p∈frontier (Metric.ball (0:Point 2) 1 ∩ (Metric.closedBall c r)ᶜ) at hp
  have hp' := frontier_inter_subset (Metric.ball (0:Point 2) 1)
    (Metric.closedBall c r)ᶜ hp
  rcases hp' with houter|hinner
  · have hp0 : dist p 0=1 := frontier_ball_subset_sphere houter.1
    obtain ⟨e,he⟩ := localBall 0 p 1 (by norm_num) hp0
    let ρ := min (1/2:ℝ) (δ/2)
    have hρ : 0<ρ := lt_min (by norm_num) (by positivity)
    refine ⟨e,1,ρ,1,fun y => profile 1 ‖y‖,hρ,?_,
      (profileLip 1 (by norm_num)).lipschitzOnWith,?_⟩
    · simp [profileZero 1 (by norm_num)]
    · intro x hx
      have hx' : dist x p < ρ := hx
      have houter := he x (lt_of_lt_of_le hx' (min_le_left _ _))
      have hdist : r<dist x c := by
        have h1 := dist_triangle p x c
        have h2 := dist_triangle p c 0
        rw [dist_comm p x] at h1
        have hsmall := hx'.trans_le (min_le_right _ _)
        dsimp [δ] at hsmall
        linarith
      exact ⟨fun h=>houter.mp h.1,fun h=>⟨houter.mpr h,not_le_of_gt hdist⟩⟩
  · have hpF : p∈frontier (Metric.closedBall c r) := by simpa using hinner.2
    have hpr : dist p c=r := frontier_closedBall_subset_sphere hpF
    obtain ⟨e,he⟩ := localExterior c p r hr hpr
    let ρ := min (r/2) (δ/2)
    have hρ : 0<ρ := lt_min (by positivity) (by positivity)
    refine ⟨e,1,ρ,1,fun y => -(profile r ‖y‖),hρ,?_,
      (profileLip r hr).neg.lipschitzOnWith,?_⟩
    · simp [profileZero r hr]
    · intro x hx
      have hx' : dist x p<ρ := hx
      have hinner := he x (lt_of_lt_of_le hx' (min_le_left _ _))
      have hdist : dist x 0<1 := by
        have h1 := dist_triangle x p c
        have h2 := dist_triangle x c 0
        have hsmall := hx'.trans_le (min_le_right _ _)
        dsimp [δ] at hsmall
        linarith
      exact ⟨fun h=>hinner.mp h.2,fun h=>⟨hdist,hinner.mpr h⟩⟩

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.domain_eq_sdiff
#print axioms EccentricPolya.SobolevTransverse.domainLipschitzBoundary
