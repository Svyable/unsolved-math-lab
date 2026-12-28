import EccentricPolyaClosed
import EccentricPolyaAngular

namespace EccentricPolya.Analytic

theorem through300 {E : Type} [AddCommGroup E] [Module ℝ E]
    {M A : Disks E} {F : Nat → Nat} {k : Nat} {r d μ : ℝ}
    (lo : 10 ≤ k) (hi : k < 301) (hr : 0 < r) (small : r < 1)
    (inside : |d| ≤ 1-r)
    (law : Miller.DiskLaw F)
    (trig : Angular k ((k+1)/2) r |d| μ)
    (split : Split F k r μ) (mass : Nested M) (energy : Nested A)
    (data : BasisData M A) (gap : Gap M A k r |d| μ) :
    (1-r^2)*μ < 4*(k:ℝ) :=
  Trial.through300 lo hi hr small inside law
    (angular hr (abs_nonneg d) inside trig) (cut hr split)
    (variational hr small (abs_nonneg d) inside mass energy data gap)

end EccentricPolya.Analytic
#print axioms EccentricPolya.Analytic.through300
