/-
Pell fundamentality certificates independent of continued-fraction minimality.
A positive solution is fundamental if its x-coordinate is excluded from
every possible prime power of a smaller positive unit. The exclusion
uses exact consecutive-coordinate brackets.
-/
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace Erdos649PellRoot

/-- Normalize an arbitrary Pell unit using the certified special Pell
sequence with initial real coordinate a. -/
theorem normalize_pell {D : ℤ} (f : Pell.Solution₁ D) (a : ℕ)
    (ha : 1 < a) (hx : f.x = (a : ℤ)) (n : ℕ) :
    (f^n).x = (Pell.xn ha n : ℤ) ∧
    (f^n).y = f.y*(Pell.yn ha n : ℤ) := by
  induction n with
  | zero => simp [Pell.Solution₁.x_one,Pell.Solution₁.y_one]
  | succ n ih =>
    have hV := Pell.xz_succ ha n
    rw [Pell.dz_val ha] at hV
    change (Pell.xn ha (n+1) : ℤ) =
      (Pell.xn ha n : ℤ)*(a : ℤ) +
        ((a : ℤ)*(a : ℤ)-1)*(Pell.yn ha n : ℤ) at hV
    have hU := Pell.yz_succ ha n
    change (Pell.yn ha (n+1) : ℤ) =
      (Pell.xn ha n : ℤ)+(Pell.yn ha n : ℤ)*(a : ℤ) at hU
    have hnorm : D*f.y^2 = (a : ℤ)*(a : ℤ)-1 := by
      rw [f.prop_y,hx,pow_two]
    constructor
    · rw [pow_succ,Pell.Solution₁.x_mul,ih.1,ih.2,hx,hV]
      calc
        (Pell.xn ha n : ℤ)*(a : ℤ)+D*(f.y*(Pell.yn ha n : ℤ)*f.y) =
          (Pell.xn ha n : ℤ)*(a : ℤ)+(D*f.y^2)*(Pell.yn ha n : ℤ) := by ring
        _ = _ := by rw [hnorm]
    · rw [pow_succ,Pell.Solution₁.y_mul,ih.1,ih.2,hx,hU]
      ring

/-- Both normalized coordinates are monotone in the initial x-coordinate.
This lets one verify root exclusion by two consecutive comparisons. -/
theorem coord_monotone {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : a ≤ b) (n : ℕ) :
    Pell.xn ha n ≤ Pell.xn hb n ∧ Pell.yn ha n ≤ Pell.yn hb n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hD : a*a-1 ≤ b*b-1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul hab hab) 1
    have hxa : Pell.xn ha (n+1) =
        Pell.xn ha n*a+(a*a-1)*Pell.yn ha n := Pell.xn_succ ha n
    have hxb : Pell.xn hb (n+1) =
        Pell.xn hb n*b+(b*b-1)*Pell.yn hb n := Pell.xn_succ hb n
    constructor
    · rw [hxa,hxb]
      exact Nat.add_le_add (Nat.mul_le_mul ih.1 hab) (Nat.mul_le_mul hD ih.2)
    · rw [Pell.yn_succ,Pell.yn_succ]
      exact Nat.add_le_add ih.1 (Nat.mul_le_mul ih.2 hab)

/-- A positive Pell x-coordinate lies strictly between the power images
of consecutive possible integer roots (or below the first image). -/
def RootBracket (x l : ℕ) : Prop :=
  x < Pell.xn (by decide : 1 < (2 : ℕ)) l ∨
    ∃ z : ℕ, ∃ hz : 1 < z,
      Pell.xn hz l < x ∧ x < Pell.xn (show 1 < z+1 by omega) l

theorem bracket_excludes (x l z : ℕ) (hz : 1 < z) (h : RootBracket x l) :
    Pell.xn hz l ≠ x := by
  intro he
  rcases h with hsmall | ⟨t,ht,hl,hu⟩
  · have hle := (coord_monotone (by decide : 1 < (2:ℕ)) hz
      (by omega) l).1
    omega
  · by_cases hle : z ≤ t
    · have h' := (coord_monotone hz ht hle l).1
      omega
    · have ht' : 1 < t+1 := by omega
      have h' := (coord_monotone ht' hz (by omega) l).1
      omega

theorem positive_power_x_gt_one {D : ℤ} (f : Pell.Solution₁ D)
    (hD : 0 < D) (hx : 1 < f.x) (hy : 0 < f.y)
    (k : ℕ) (hk : 0 < k) : 1 < (f^k).x := by
  have hxp := Pell.Solution₁.x_pow_pos (zero_lt_one.trans hx) k
  have hyp : 0 < (f^k).y := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hj]
    exact Pell.Solution₁.y_pow_succ_pos (zero_lt_one.trans hx) hy j
  have he := (f^k).prop_x
  have hys : 0 < (f^k).y^2 := by positivity
  have hprod := mul_pos hD hys
  by_contra! h
  have h1 : (f^k).x=1 := by omega
  rw [h1] at he
  norm_num at he
  omega

/-- A certificate for a computed positive solution's fundamentality.
Only prime exponents up to B need testing, where x<2^(B+1).
No continued-fraction search is trusted. -/
theorem fundamental_of_root_brackets {D : ℤ} (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (x B : ℕ)
    (hcast : f.x = (x : ℤ)) (hB : x < 2^(B+1))
    (hcert : ∀ l : ℕ, l.Prime → l ≤ B → RootBracket x l) :
    Pell.IsFundamental f := by
  have hD := Pell.Solution₁.d_pos_of_one_lt_x hx
  have hns := Pell.Solution₁.d_nonsquare_of_one_lt_x hx
  obtain ⟨g,hg⟩ := Pell.IsFundamental.exists_of_not_isSquare hD hns
  obtain ⟨k,hk⟩ := hg.eq_pow_of_nonneg (zero_lt_one.trans hx) hy.le
  have hk0 : k ≠ 0 := by
    intro he
    rw [he,pow_zero] at hk
    rw [hk,Pell.Solution₁.x_one] at hx
    omega
  by_cases h1 : k = 1
  · rw [hk,h1,pow_one]
    exact hg
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨j,hj⟩ := hld
  have hj0 : j ≠ 0 := by
    intro h
    apply hk0
    rw [hj,h,mul_zero]
  let w := g^j
  have hw : 1 < w.x :=
    positive_power_x_gt_one g hD hg.1 hg.2.1 j hj0.bot_lt
  let z := w.x.toNat
  have hzcast : (z : ℤ) = w.x := Int.toNat_of_nonneg (by omega)
  have hz : 1 < z := by omega
  have hf : f = w^l := by
    rw [hk,hj,mul_comm l j,pow_mul]
  have hv := (normalize_pell w z hz hzcast.symm l).1
  rw [← hf,hcast] at hv
  have hV : x = Pell.xn hz l := by exact_mod_cast hv
  have hpow : 2^l ≤ x := by
    rw [hV]
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ z) l).trans
      (Pell.xn_ge_a_pow hz l)
  have hlB : l ≤ B := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show B+1 ≤ l by omega)
    omega
  exact False.elim (bracket_excludes x l z hz (hcert l hl hlB) hV.symm)

#print axioms normalize_pell
#print axioms coord_monotone
#print axioms bracket_excludes
#print axioms positive_power_x_gt_one
#print axioms fundamental_of_root_brackets
end Erdos649PellRoot
