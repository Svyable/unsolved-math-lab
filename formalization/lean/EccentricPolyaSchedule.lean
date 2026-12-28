namespace EccentricPolya.Window

structure Panel where
  t : Nat
  u : Nat
  w : Nat

def charge (k : Nat) := ((k+1)/2)*((k+1)/2+1)

def walk (k : Nat) : Nat → Nat → List Panel → Bool
  | a, b, [] => decide (0 < b ∧ a ≤ b ∧ (charge k*(b-a))^2*b < 16*k*k*a^3)
  | a, b, p::ps => decide (0 < b ∧ b*p.t ≤ a*p.t+b*p.w) && walk k p.u p.t ps

def audit : Nat → List (List Panel) → Bool
  | _, [] => true
  | k, xs::xss => walk k 0 1 xs && audit (k+1) xss

theorem audited {k m : Nat} {xss : List (List Panel)} (ok : audit m xss = true)
    (lo : m ≤ k) (hi : k < m+xss.length) :
    ∃ xs, xss[k-m]? = some xs ∧ walk k 0 1 xs = true := by
  induction xss generalizing m with
  | nil => simp at hi; omega
  | cons xs xss ih =>
    simp only [audit, Bool.and_eq_true] at ok
    simp only [List.length_cons] at hi
    by_cases h : k = m
    · subst k
      exact ⟨xs, by simp, ok.1⟩
    · obtain ⟨ys,hy,hz⟩ := ih ok.2 (by omega) (by omega)
      refine ⟨ys, ?_, hz⟩
      rw [show k-m = k-(m+1)+1 by omega, List.getElem?_cons_succ]
      exact hy

end EccentricPolya.Window
