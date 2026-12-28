import EccentricPolyaMetric
import EccentricPolyaGlobal
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

structure Coordinates (d r : ℝ) where
  a : ℝ
  H : ℝ
  T : ℝ
  σ : ℝ
  sign : |σ| = 1
  ha : 0 ≤ a
  lt : a < 1
  hp : 0 < H
  tp : 0 < T
  wrap : H*T = 2*π
  id : imageRadius a H 0 = r
  gap : 1-r ≤ 1/8 → H ≤ 4*(1-r)*(1-a)
  chart : BijOn (point a H σ) (patch T) (domain d r)

variable {d r x : ℝ}

theorem coordinates (hr : 0 < r) (inside : |d| < 1-r) :
    Nonempty (Coordinates d r) := by
  obtain ⟨a,H,ha,lt,hp,id,gap,b⟩ := identify (abs_nonneg d) hr (by linarith)
  let T := 2*π/H
  have wrap : H*T = 2*π := mul_div_cancel₀ _ hp.ne'
  have j := b.comp (polarChart hp wrap)
  rcases le_total 0 d with h|h
  · refine ⟨⟨a,H,T,1,abs_one,ha,lt,hp,by unfold T; positivity,wrap,id,gap,?_⟩⟩
    rw [abs_of_nonneg h] at j
    unfold point
    simpa [Function.comp_def,Function.uncurry_def] using j
  · refine ⟨⟨a,H,T,-1,by norm_num,ha,lt,hp,by unfold T; positivity,wrap,id,gap,?_⟩⟩
    rw [abs_of_nonpos h] at j
    have e (z : ℂ) : -z ∈ domain d r ↔ z ∈ domain (-d) r := by
      simp only [domain,mem_ofPred_eq,norm_neg,Complex.ofReal_neg,sub_neg_eq_add,
        show -z-(d:ℂ) = -(z+d) by ring]
    have k : BijOn (fun z : ℂ => -z) (domain (-d) r) (domain d r) :=
      ⟨fun z hz => (e z).mpr hz,fun _ _ _ _ eq => neg_injective eq,fun z hz =>
        ⟨-z,(e _).mp (by simpa),neg_neg z⟩⟩
    unfold point
    simpa [Function.comp_def,Function.uncurry_def] using k.comp j

namespace Coordinates
variable (c : Coordinates d r)
def map := point c.a c.H c.σ
def jac (y t : ℝ) := ‖tangent c.a c.H c.σ y t‖^2

/-- The two coordinate derivatives differ by a quarter turn. -/
theorem conformal (y t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (fun u => c.map (u,t)) (v*Complex.I) y ∧
      HasDerivAt (fun u => c.map (y,u)) v t ∧ c.jac y t = ‖v‖^2 := by
  obtain ⟨dy,dt,pos,_⟩ := metric (x:=1) ⟨c.ha,c.lt,c.hp,one_pos⟩ c.sign y t ht
  exact ⟨_,norm_pos_iff.mp pos,dy,dt,rfl⟩

/-- A physical test function on the ring is represented on the periodic
strip. Both true circles have unrestricted trace. The energy density is
the inverse metric times the squared gradient minus the spectral mass,
multiplied by the Jacobian. -/
def rayleigh (x : ℝ) (U P V : Box.Field) :=
  ∫ y in (0:ℝ)..c.T, ∫ t in (0:ℝ)..1,
    ((P y t^2 + V y t^2)/c.jac y t - x^2*U y t^2)*c.jac y t

def Realizes (f : ℂ → ℝ) (U : Box.Field) :=
  ∀ p ∈ patch c.T, f (c.map p) = U p.1 p.2

theorem energyEq (xp : 0 < x) (U P V : Box.Field) :
    c.rayleigh x U P V = energy 0 c.T (weight c.a c.H x) U P V := by
  unfold rayleigh energy density Shoot.row
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨_,_,p,eq⟩ := metric (x:=x) ⟨c.ha,c.lt,c.hp,xp⟩ c.sign y t ht
  dsimp only [jac]
  rw [← eq,sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos p).ne']
  ring

end Coordinates
end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.coordinates
#print axioms EccentricPolya.Ring.Coordinates.conformal
#print axioms EccentricPolya.Ring.Coordinates.energyEq
