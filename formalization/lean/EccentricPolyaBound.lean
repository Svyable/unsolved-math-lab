import EccentricPolyaThrough
import EccentricPolyaSigns
import EccentricPolyaLedger

namespace EccentricPolya.Miller
open Window

/-- Only the seven exceptional strips need trial-space data. -/
theorem through300 {F : Nat → Nat} {k : Nat} {r μ : ℝ}
    (lo : 10 ≤ k) (hi : k < 301) (hr : 0 < r) (small : r < 1)
    (law : DiskLaw F)
    (angular : r^3*μ ≤ (charge k:ℝ))
    (cut : ∀ t u : Nat, r^2*t ≤ (u:ℝ) → k+F u < F t → 1000000*μ < 4*(t:ℝ))
    (trial : ∀ p : Panel, strip k p = true →
      (1-r^2)*p.t ≤ (p.w:ℝ) → r^2*p.t ≤ (p.u:ℝ) → (1-r^2)*μ < 4*(k:ℝ)) :
    (1-r^2)*μ < 4*(k:ℝ) := by
  apply Window.through300 lo hi hr small angular cut
  intro xs row p hp
  have ok := bookedRow charged lo row p hp
  rcases discharge ledgerOK (readSound law) ok with h | h
  · exact Or.inl h
  · refine Or.inr ⟨?_,trial p h⟩
    by_contra bad
    have neq : p.t ≠ 10^10 := bad
    simp [strip, strips, neq, bad] at h

end EccentricPolya.Miller
#print axioms EccentricPolya.Miller.through300
