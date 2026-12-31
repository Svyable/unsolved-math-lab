import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace NovelFreeVariants
/-- Sorted triples with equal first three power moments are identical. -/
theorem three_moments_sorted_unique (a b c d e f : ℤ)
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) (hef : e ≤ f)
    (hs : a+b+c = d+e+f)
    (hsq : a^2+b^2+c^2 = d^2+e^2+f^2)
    (hcu : a^3+b^3+c^3 = d^3+e^3+f^3) :
    a = d ∧ b = e ∧ c = f := by
  have hp : a*b+a*c+b*c = d*e+d*f+e*f := by
    have hs2 := congrArg (fun x : ℤ => x^2) hs
    have hh : 2*(a*b+a*c+b*c) = 2*(d*e+d*f+e*f) := by
      linear_combination hs2 - hsq
    omega
  have hprod : a*b*c = d*e*f := by
    have hs3 := congrArg (fun x : ℤ => x^3) hs
    have hpS := congrArg (fun x : ℤ => x*(a+b+c)) hp
    have hsP := congrArg (fun x : ℤ => x*(d*e+d*f+e*f)) hs
    have hh : 3*(a*b*c) = 3*(d*e*f) := by
      linear_combination 3*hpS + 3*hsP - hs3 + hcu
    omega
  have hpoly (x : ℤ) : (x-a)*(x-b)*(x-c) = (x-d)*(x-e)*(x-f) := by
    calc
      (x-a)*(x-b)*(x-c) = x^3 - (a+b+c)*x^2 + (a*b+a*c+b*c)*x - a*b*c := by ring
      _ = x^3 - (d+e+f)*x^2 + (d*e+d*f+e*f)*x - d*e*f := by rw [hs, hp, hprod]
      _ = (x-d)*(x-e)*(x-f) := by ring
  have haroot : (a-d)*(a-e)*(a-f) = 0 := by
    rw [← hpoly a]
    ring
  have hdroot : (d-a)*(d-b)*(d-c) = 0 := by
    rw [hpoly d]
    ring
  have hda : d ≤ a := by
    rcases mul_eq_zero.mp haroot with h | h
    · rcases mul_eq_zero.mp h with h | h <;> omega
    · omega
  have had : a ≤ d := by
    rcases mul_eq_zero.mp hdroot with h | h
    · rcases mul_eq_zero.mp h with h | h <;> omega
    · omega
  have hae : a = d := by omega
  subst d
  have hss : b+c = e+f := by omega
  have hs2 := congrArg (fun x : ℤ => x^2) hss
  have hpp : b*c = e*f := by
    have hh : 2*(b*c) = 2*(e*f) := by linear_combination hs2 - hsq
    omega
  have hbroot : (b-e)*(b-f) = 0 := by
    have hsm := congrArg (fun x : ℤ => b*x) hss
    linear_combination hsm - hpp
  rcases mul_eq_zero.mp hbroot with h | h
  · have hbe : b = e := by omega
    exact ⟨rfl, hbe, by omega⟩
  · have hbf : b = f := by omega
    exact ⟨rfl, by omega, by omega⟩
#print axioms three_moments_sorted_unique
end NovelFreeVariants
