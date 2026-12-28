import EccentricPolyaTiles
import EccentricPolyaBound

namespace EccentricPolya.Trial

def AllTiles : Prop := ∀ (k l h : Nat), (k,l,h) ∈ Miller.strips → Tile k l h 0 (100000-l)

theorem fromTiles (all : AllTiles) {F : Nat → Nat} {k : Nat} {r d μ : ℝ}
    (lo : 10 ≤ k) (hi : k < 301) (hr : 0 < r) (small : r < 1)
    (hd : 0 ≤ d) (inside : d ≤ 1-r)
    (law : Miller.DiskLaw F)
    (angular : r^3*μ ≤ (Window.charge k:ℝ))
    (cut : ∀ t u : Nat, r^2*t ≤ (u:ℝ) → k+F u < F t → 1000000*μ < 4*(t:ℝ))
    (variational : Variational k r d μ) :
    (1-r^2)*μ < 4*(k:ℝ) := by
  apply Miller.through300 lo hi hr small law angular cut
  intro p mem left right
  obtain ⟨⟨i,l,h⟩,hmem,hyes⟩ := List.any_eq_true.mp mem
  change decide (k=i ∧ p.t=10^10 ∧ p.u=h*h ∧ p.w+l*l=10^10) = true at hyes
  obtain ⟨rfl,ht,hu,hw⟩ := of_decide_eq_true hyes
  have T : (p.t:ℝ) = 10000000000 := by exact_mod_cast ht
  have U : (p.u:ℝ) = (h:ℝ)*h := by exact_mod_cast hu
  have W : (p.w:ℝ)+(l:ℝ)*l = 10000000000 := by exact_mod_cast hw
  rw [T] at left
  rw [T,U] at right
  exact stripBound (all k l h hmem) variational hr hd inside
    (by linarith only [W,left]) (by linarith only [right])

end EccentricPolya.Trial
#print axioms EccentricPolya.Trial.fromTiles

