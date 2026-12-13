/-
Fixed-exponent fresh primes in all even bases of square class 2, 3, 6.
Unlike the progression construction in AllPrimitiveRays, the exponent
threshold is independent of the base. This excludes the full-order sector
at p = d*l+1, not the lower-order sectors of the reverse question.
-/
import AllPrimitiveRays
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace Erdos649UniformSector
open Erdos649AllRays

/-- If y is even, the old-prime-supported part of y^l-1 divides l(y-1).
This is exactly the LTE valuation budget, not a numerical estimate. -/
theorem old_support_divides (y l f : ℕ) (hy : 1 < y) (hy2 : 2 ∣ y)
    (hl : l.Prime) (hf : f ≠ 0) (hdiv : f ∣ y^l-1)
    (hs : ∀ r : ℕ, r.Prime → r ∣ f → r ∣ y-1) :
    f ∣ (y-1)*l := by
  have hR0 : y-1 ≠ 0 := by omega
  have hyl : y ≤ y^l := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < y) hl.one_lt.le
  have hN0 : y^l-1 ≠ 0 := by omega
  apply (Nat.factorization_prime_le_iff_dvd hf (mul_ne_zero hR0 hl.ne_zero)).mpr
  intro r hr
  by_cases hrf : r ∣ f
  · have hrR := hs r hr hrf
    have hrY : ¬ r ∣ y := by
      intro h
      have hd := Nat.dvd_sub h hrR
      have he : y-(y-1)=1 := by omega
      rw [he] at hd
      exact hr.not_dvd_one hd
    have hr2 : r ≠ 2 := by
      intro h
      subst r
      exact hrY hy2
    let _ : Fact r.Prime := ⟨hr⟩
    have hval := padicValNat.pow_sub_pow (p:=r) (x:=y) (y:=1)
      (hr.odd_of_ne_two hr2) hy hrR hrY hl.ne_zero
    simp only [one_pow] at hval
    have hfac := ((Nat.factorization_le_iff_dvd hf hN0).mpr hdiv) r
    calc
      f.factorization r ≤ (y^l-1).factorization r := hfac
      _ = ((y-1)*l).factorization r := by
        rw [Nat.factorization_mul hR0 hl.ne_zero, Finsupp.add_apply,
          Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
        exact hval
  · rw [Nat.factorization_eq_zero_of_not_dvd hrf]
    exact Nat.zero_le _

theorem fresh_of_large_factor (y l f : ℕ) (hy : 1 < y) (hy2 : 2 ∣ y)
    (hl : l.Prime) (hdiv : f ∣ y^l-1) (hlarge : (y-1)*l < f) :
    ∃ r : ℕ, r.Prime ∧ r ∣ f ∧ ¬ r ∣ y-1 := by
  by_contra h
  have hs : ∀ r : ℕ, r.Prime → r ∣ f → r ∣ y-1 := by
    intro r hr hrf
    by_contra hrR
    exact h ⟨r, hr, hrf, hrR⟩
  have hd := old_support_divides y l f hy hy2 hl (by omega) hdiv hs
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Nat.mul_pos (by omega) hl.pos) hd)

theorem two_power_growth (j : ℕ) : 4 ≤ j → 2*j+1 < 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj
    by_cases h : 4 ≤ j
    · have hh := ih h
      rw [pow_succ]
      omega
    · have he : j=3 := by omega
      subst j
      decide

/-- A uniform growth estimate; the threshold l>2d is independent of x. -/
theorem power_beats_old (x d l : ℕ) (hx : 2 ≤ x) (hd : 4 ≤ d)
    (hl : 2*d < l) : 2*(l*x^d) < x^l := by
  let j := l-d-1
  have hj : 4 ≤ j := by dsimp [j]; omega
  have hle : l ≤ 2*j+1 := by dsimp [j]; omega
  have hxj : l < x^j :=
    (lt_of_le_of_lt hle (two_power_growth j hj)).trans_le (Nat.pow_le_pow_left hx j)
  have hpos : 0 < x^d := pow_pos (by omega) _
  have hEq : l=d+j+1 := by dsimp [j]; omega
  calc
    2*(l*x^d) = (2*l)*x^d := by rw [mul_assoc]
    _ < (2*x^j)*x^d := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hxj (by decide)) hpos
    _ ≤ (x*x^j)*x^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx)
    _ = x^l := by rw [hEq,pow_succ,pow_add]; ac_rfl

theorem factor_lower (k : Kind) (T : ℕ) (hT : 1 ≤ T) :
    X k T ≤ 2*A k T ∧ A k T ≤ B k T := by
  have hT2 : 1 ≤ T^2 := one_le_pow₀ hT
  cases k <;> simp only [X,D,A,B] <;> constructor
  · nlinarith
  · omega
  · nlinarith
  · omega
  · nlinarith [Nat.zero_le (T^3), Nat.zero_le (T^4)]
  · omega

theorem order_bound {r x m : ℕ} (hr : r.Prime) (hm : 0 < m)
    (ho : orderOf (x : ZMod r) = m) : m+1 ≤ r := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hpow : (x : ZMod r)^m=1 := by rw [← ho,pow_orderOf_eq_one]
  have hnz : (x : ZMod r) ≠ 0 := by
    intro hz
    rw [hz,zero_pow hm.ne'] at hpow
    exact zero_ne_one hpow
  have hd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hd
  have h := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r-1) hd
  omega

/-- For every even base of the three square classes and every sufficiently
large prime l, TWO distinct primes have order exactly d*l.
The quantifier order is stronger than choosing l after the base. -/
theorem uniform_order_pair (k : Kind) (t l : ℕ) (hx2 : 2 ∣ X k t)
    (hl : l.Prime) (hlg : 2*d k < l) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧
      orderOf (X k t : ZMod p) = d k*l ∧
      orderOf (X k t : ZMod r) = d k*l := by
  let x := X k t
  have hx : 2 ≤ x := base_ge_two k t
  have hd4 : 4 ≤ d k := by cases k <;> decide
  have hd0 : 0 < d k := degree_pos k
  have hlg2 : 2 < l := by omega
  have hlo := hl.odd_of_ne_two (by omega)
  let j := (l-1)/2
  have hle : l=2*j+1 := by
    have h := Nat.odd_iff.mp hlo
    have hh := Nat.mod_add_div l 2
    dsimp [j]
    omega
  have hj : 0 < j := by omega
  let s := (t+1)*x^j
  let T := s-1
  have hxj : x ≤ x^j := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x) hj
  have hs : 2 ≤ s := by
    dsimp [s]
    have h := Nat.le_mul_of_pos_left (x^j) (by omega : 0 < t+1)
    omega
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hTs : T+1=s := by dsimp [T]; omega
  have he : X k T = X k t ^ l := by
    calc
      X k T = x*(x^j)^2 := by
        simp only [X,hTs,s,mul_pow,x]
        ring
      _ = x^l := by
        rw [← pow_mul,← pow_succ']
        congr 1
        omega
  have hy : 1 < x^d k := by
    have h := Nat.pow_le_pow_right (by omega : 0 < x) hd0
    rw [pow_one] at h
    omega
  have hy2 : 2 ∣ x^d k := dvd_pow hx2 hd0.ne'
  obtain ⟨ha,hb⟩ := factor_lower k T hT
  have hpow := power_beats_old x (d k) l hx hd4 hlg
  have hxa : x^l ≤ 2*A k T := by simpa only [he] using ha
  have hlargeA : (x^d k-1)*l < A k T := by
    have h1 : (x^d k-1)*l ≤ x^d k*l :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : x^d k*l=l*x^d k := mul_comm _ _
    omega
  have hlargeB : (x^d k-1)*l < B k T := hlargeA.trans_le hb
  obtain ⟨hAd,hBd⟩ := old_factors_divide k T
  have hpowEq : X k T ^ d k - 1 = (x^d k)^l-1 := by
    rw [he,← pow_mul,mul_comm l (d k),pow_mul]
  rw [hpowEq] at hAd hBd
  obtain ⟨p,hp,hpa,hpR⟩ := fresh_of_large_factor _ l _ hy hy2 hl hAd hlargeA
  obtain ⟨r,hr,hrb,hrR⟩ := fresh_of_large_factor _ l _ hy hy2 hl hBd hlargeB
  obtain ⟨hpo,hp3⟩ := fresh_order k t T l p hl hp he
    (dvd_mul_of_dvd_left hpa _) hpR
  obtain ⟨hro,_⟩ := fresh_order k t T l r hl hr he
    (dvd_mul_of_dvd_right hrb _) hrR
  have hne : p ≠ r := by
    intro h
    subst r
    exact distinct_factors k T p hp hp3 hpa hrb
  exact ⟨p,r,hp,hr,hne,hpo,hro⟩

/-- A simultaneous full-order exclusion across every even base in this
square class. The target prime is fixed; the larger blocker can vary
with the base. -/
theorem full_order_sector (k : Kind) (t l b : ℕ)
    (hx2 : 2 ∣ X k t) (hl : l.Prime) (hlg : 2*d k < l)
    (hord : orderOf (X k t : ZMod (d k*l+1)) = d k*l)
    (hb : 0 < b) :
    (X k t ^ b-1).maxPrimeFac ≠ d k*l+1 := by
  obtain ⟨p,r,hp,hr,hne,hpo,hro⟩ := uniform_order_pair k t l hx2 hl hlg
  have hd : 0 < d k*l := Nat.mul_pos (degree_pos k) hl.pos
  have hpge := order_bound hp hd hpo
  have hrge := order_bound hr hd hro
  by_cases h : d k*l+1 < p
  · exact equal_order_excludes _ _ _ (base_ge_two k t) hp h (hord.trans hpo.symm) b hb
  · have h' : d k*l+1 < r := by omega
    exact equal_order_excludes _ _ _ (base_ge_two k t) hr h' (hord.trans hro.symm) b hb

theorem sector_53 (t b : ℕ) (h2 : 2 ∣ X Kind.two t)
    (ho : orderOf (X Kind.two t : ZMod 53) = 52) (hb : 0 < b) :
    (X Kind.two t ^ b-1).maxPrimeFac ≠ 53 :=
  full_order_sector Kind.two t 13 b h2 (by decide) (by decide) ho hb

theorem sector_79 (t b : ℕ) (h2 : 2 ∣ X Kind.three t)
    (ho : orderOf (X Kind.three t : ZMod 79) = 78) (hb : 0 < b) :
    (X Kind.three t ^ b-1).maxPrimeFac ≠ 79 :=
  full_order_sector Kind.three t 13 b h2 (by decide) (by decide) ho hb

theorem sector_373 (t b : ℕ) (h2 : 2 ∣ X Kind.six t)
    (ho : orderOf (X Kind.six t : ZMod 373) = 372) (hb : 0 < b) :
    (X Kind.six t ^ b-1).maxPrimeFac ≠ 373 :=
  full_order_sector Kind.six t 31 b h2 (by decide) (by decide) ho hb

/-- Lower-order directions really can realize a target from the family:
54-1=53; this is not in the full-order sector. -/
theorem lower_order_control :
    (54-1 : ℕ).maxPrimeFac = 53 ∧ (54 : ℕ).maxPrimeFac = 3 := by
  decide +kernel

#print axioms old_support_divides
#print axioms fresh_of_large_factor
#print axioms two_power_growth
#print axioms power_beats_old
#print axioms factor_lower
#print axioms order_bound
#print axioms uniform_order_pair
#print axioms full_order_sector
#print axioms sector_53
#print axioms sector_79
#print axioms sector_373
#print axioms lower_order_control
end Erdos649UniformSector
