import PolyaSobolevMinMax
import PolyaSobolevLipschitz
import HighDimensionalNeumannPolya.LipschitzMinMax

/-!
# First eccentric Neumann eigenvalue through the native donor operator

This composes actual Sobolev trial positivity and actual geometric
admissibility with the donor's dimension-independent spectral min–max
identity. It is not the high-dimensional Pólya theorem.
-/
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
namespace EccentricPolya.SobolevTransverse
open NeumannProduct (Point)
open HighDimensionalNeumannPolya

/-- Actual bounded connected Lipschitz domain, built from its two circles. -/
def admissibleDomain (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    LipschitzDomain 2 where
  domain := domain d r
  connected := domainConnected d r hr hfit
  bounded := by
    rw [domain_eq_sdiff]
    exact Metric.isBounded_ball.subset sdiff_subset
  boundary := domainLipschitzBoundary d r hr hfit

/-- Genuine first positive Neumann eigenvalue of the eccentric planar drum,
ordered from zero and counted with multiplicity in the donor convention. -/
theorem actualFirstEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 1 < 4 := by
  have hr1 : r < 1 := by linarith [abs_nonneg d]
  have hq : 0<1-r^2 := by nlinarith
  have hv := actualVariationalFirst d r hr hfit
  have he := (admissibleDomain d r hr hfit).variationalLevel_eq_mu (by decide) 1
  change ComplexNeumann.variationalLevel (domain d r) 1 =
    ENNReal.ofReal ((admissibleDomain d r hr hfit).mu 1) at he
  rw [he] at hv
  have hb := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<4/(1-r^2))).mp hv
  have h := (lt_div_iff₀ hq).mp hb
  rwa [mul_comm] at h

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.admissibleDomain
#print axioms EccentricPolya.SobolevTransverse.actualFirstEigenvalue
