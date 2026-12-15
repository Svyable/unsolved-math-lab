/-
Pure-power branch of Tong's reverse question, q = 3.
Classical Aurifeuilian factorization and same-order obstruction.
The mixed successors 2^a * 3^b are not covered.
-/
import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true

namespace Erdos649ReverseThree

def L (t : ℕ) : ℕ := 84 * t + 1
def K (t : ℕ) : ℕ := 42 * t + 1
def X (t : ℕ) : ℕ := 3 ^ L t
def Y (t : ℕ) : ℕ := 3 ^ K t
def A (t : ℕ) : ℕ := X t + 1 - Y t
def B (t : ℕ) : ℕ := X t + 1 + Y t

theorem split_sum (t : ℕ) : A t + Y t = X t + 1 := by
  have h : Y t ≤ X t := Nat.pow_le_pow_right (by decide) (by unfold K L; omega)
  exact Nat.sub_add_cancel (h.trans (Nat.le_succ _))

theorem factor_identity (t : ℕ) : A t * B t + X t = X t ^ 2 + 1 := by
  have hY : Y t ^ 2 = 3 * X t := by
    unfold Y X
    rw [← pow_mul, ← pow_succ']
    congr 1
    unfold K L
    omega
  have hB : B t = A t + 2 * Y t := by unfold B; have := split_sum t; omega
  have h : A t * B t + Y t ^ 2 = (X t + 1) ^ 2 := by
    calc
      A t * B t + Y t ^ 2 = (A t + Y t) ^ 2 := by rw [hB]; ring
      _ = (X t + 1) ^ 2 := by rw [split_sum]
  rw [hY] at h
  nlinarith only [h]

theorem factor_bounds (t : ℕ) (ht : 0 < t) : 7 < A t ∧ 7 < B t := by
  have hY : 9 ≤ Y t := Nat.pow_le_pow_right (by decide : 0 < 3) (by unfold K; omega : 2 ≤ K t)
  have hXY : 3 * Y t ≤ X t := by
    unfold X Y
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold K L; omega)
  have ha := split_sum t
  unfold B
  omega

private theorem pow49 (t : ℕ) : (3 : ZMod 49) ^ (42 * t + 1) = 3 := by
  rw [pow_add, pow_mul, show (3 : ZMod 49) ^ 42 = 1 by decide, one_pow, one_mul, pow_one]

theorem factor_residues (t : ℕ) : A t % 49 = 1 ∧ B t % 49 = 7 := by
  have hX : (X t : ZMod 49) = 3 := by
    unfold X L
    rw [Nat.cast_pow, Nat.cast_ofNat, show 84 * t + 1 = 42 * (2 * t) + 1 by omega]
    exact pow49 (2 * t)
  have hY : (Y t : ZMod 49) = 3 := by
    unfold Y K
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow49 t
  have hs := congrArg (fun z : ℕ => (z : ZMod 49)) (split_sum t)
  simp only [Nat.cast_add, Nat.cast_one, hX, hY] at hs
  have hA : (A t : ZMod 49) = ((1 : ℕ) : ZMod 49) := by
    rw [Nat.cast_one]
    linear_combination hs
  have hB : (B t : ZMod 49) = ((7 : ℕ) : ZMod 49) := by
    calc
      (B t : ZMod 49) = 3 + 1 + 3 := by
        simp only [B, Nat.cast_add, Nat.cast_one, hX, hY]
      _ = _ := by decide
  exact ⟨by simpa using (ZMod.natCast_eq_natCast_iff' _ _ 49).mp hA,
    by simpa using (ZMod.natCast_eq_natCast_iff' _ _ 49).mp hB⟩

theorem distinct_factor_primes (t : ℕ) (ht : 0 < t) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ 7 ∧ r ≠ 7 ∧
      p ∣ A t ∧ r ∣ B t := by
  obtain ⟨ha, hb⟩ := factor_bounds t ht
  obtain ⟨hAm, hBm⟩ := factor_residues t
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : A t ≠ 1)
  have hp7 : p ≠ 7 := by
    intro he
    subst p
    have := Nat.mod_eq_zero_of_dvd hpa
    omega
  have hB7 : 7 ∣ B t := Nat.dvd_of_mod_eq_zero (by omega)
  have hbe : B t = 7 * (B t / 7) := by
    have := Nat.mod_add_div (B t) 7
    have hz := Nat.mod_eq_zero_of_dvd hB7
    omega
  obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd (by omega : B t / 7 ≠ 1)
  have hr7 : r ≠ 7 := by
    intro he
    subst r
    obtain ⟨v, hv⟩ := hrb
    rw [hv] at hbe
    omega
  have hrB : r ∣ B t := by
    rw [hbe]
    exact dvd_mul_of_dvd_right hrb 7
  exact ⟨p, r, hp, hr, hp7, hr7, hpa, hrB⟩

theorem cyclotomic_relation (t s : ℕ) (hs : s ∣ A t * B t) :
    ((3 : ZMod s) ^ L t) ^ 2 + 1 = (3 : ZMod s) ^ L t := by
  have h := congrArg (fun z : ℕ => (z : ZMod s)) (factor_identity t)
  rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hs, zero_add] at h
  simpa only [X, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using h.symm

theorem order_six (s : ℕ) [Fact s.Prime] (h2 : (2 : ZMod s) ≠ 0)
    (h3 : (3 : ZMod s) ≠ 0) (x : ZMod s) (h : x ^ 2 + 1 = x) :
    orderOf x = 6 := by
  have hcube : x ^ 3 = -1 := by linear_combination (x + 1) * h
  have h6 : x ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, hcube, neg_one_sq]
  have hd := orderOf_dvd_of_pow_eq_one h6
  have h2pow : x ^ 2 ≠ 1 := by
    intro he
    have hx : x = 2 := by linear_combination he - h
    rw [hx] at he
    apply h3
    linear_combination he
  have h3pow : x ^ 3 ≠ 1 := by
    intro he
    apply h2
    linear_combination hcube - he
  have hsmall : ∀ d ≤ 6, d ∣ 6 → d ≠ 6 → d ∣ 2 ∨ d ∣ 3 := by decide +kernel
  by_contra hne
  rcases hsmall _ (Nat.le_of_dvd (by decide) hd) hd hne with htwo | hthree
  · exact h2pow (orderOf_dvd_iff_pow_eq_one.mp htwo)
  · exact h3pow (orderOf_dvd_iff_pow_eq_one.mp hthree)

theorem factor_prime_gt_three (t s : ℕ) (hs : s.Prime)
    (hd : s ∣ A t * B t) : 3 < s := by
  have h := cyclotomic_relation t s hd
  by_contra hn
  have hs2 := hs.two_le
  have hcases : s = 2 ∨ s = 3 := by omega
  rcases hcases with rfl | rfl
  · rw [show (3 : ZMod 2) = 1 by decide, one_pow, one_pow] at h
    exact (by decide : (1 : ZMod 2) + 1 ≠ 1) h
  · rw [show (3 : ZMod 3) = 0 by decide, zero_pow (by unfold L; omega)] at h
    exact (by decide : (0 : ZMod 3) ^ 2 + 1 ≠ 0) h

theorem full_order (t s : ℕ) (hl : (L t).Prime) (hs : s.Prime)
    (hs7 : s ≠ 7) (hd : s ∣ A t * B t) :
    orderOf (3 : ZMod s) = 6 * L t := by
  let _ : Fact s.Prime := ⟨hs⟩
  have hs3 := factor_prime_gt_three t s hs hd
  have h2 : (2 : ZMod s) ≠ 0 := by
    intro he
    have hh : s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 s).mp (by simpa only [Nat.cast_ofNat] using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  have h3 : (3 : ZMod s) ≠ 0 := by
    intro he
    have hh : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp (by simpa only [Nat.cast_ofNat] using he)
    have := Nat.le_of_dvd (by decide : 0 < 3) hh
    omega
  have hx := order_six s h2 h3 _ (cyclotomic_relation t s hd)
  have hdL : orderOf (3 : ZMod s) ∣ 6 * L t := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm 6 (L t), pow_mul, ← hx, pow_orderOf_eq_one]
  have hd6 : 6 ∣ orderOf (3 : ZMod s) := hx ▸ orderOf_pow_dvd (x := (3 : ZMod s)) (L t)
  obtain ⟨k, hk⟩ := hd6
  obtain ⟨u, hu⟩ := hdL
  have hkL : k ∣ L t := by
    refine ⟨u, ?_⟩
    rw [hk, Nat.mul_assoc] at hu
    omega
  rcases hl.eq_one_or_self_of_dvd k hkL with hk1 | hkL'
  · have hord : orderOf (3 : ZMod s) = 6 := by rw [hk, hk1, mul_one]
    have hpow : (3 : ZMod s) ^ 6 = 1 := hord ▸ pow_orderOf_eq_one (3 : ZMod s)
    have hd728 : s ∣ 728 := by
      apply (ZMod.natCast_eq_zero_iff 728 s).mp
      calc
        ((728 : ℕ) : ZMod s) = (3 : ZMod s) ^ 6 - 1 := by ring
        _ = 0 := by rw [hpow, sub_self]
    have hprod : s ∣ 8 * 7 * 13 := hd728
    rcases hs.dvd_mul.mp hprod with h | h
    · rcases hs.dvd_mul.mp h with h8 | h7
      · have h22 : s ∣ 2 := hs.dvd_of_dvd_pow (show s ∣ 2 ^ 3 from h8)
        have := Nat.le_of_dvd (by decide : 0 < 2) h22
        omega
      · exact False.elim (hs7 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp h7))
    · have he : s = 13 := (Nat.prime_dvd_prime_iff_eq hs (by decide)).mp h
      subst s
      have hpow3 : (3 : ZMod 13) ^ 3 = 1 := by
        have hz : (((3 : ℕ) ^ 3 : ℕ) : ZMod 13) = ((1 : ℕ) : ZMod 13) :=
          (ZMod.natCast_eq_natCast_iff' _ _ 13).mpr (by decide)
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz
      have hh := orderOf_dvd_of_pow_eq_one hpow3
      rw [hord] at hh
      exact False.elim ((by decide : ¬ (6 : ℕ) ∣ 3) hh)
  · rw [hk, hkL']

theorem factor_primes_distinct (t s : ℕ) (hs : s.Prime)
    (ha : s ∣ A t) (hb : s ∣ B t) : False := by
  let _ : Fact s.Prime := ⟨hs⟩
  have hs3 := factor_prime_gt_three t s hs (dvd_mul_of_dvd_left ha _)
  have he : B t = A t + 2 * Y t := by unfold B; have := split_sum t; omega
  have hc := congrArg (fun z : ℕ => (z : ZMod s)) he
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hb, Nat.cast_add,
    (ZMod.natCast_eq_zero_iff _ _).mpr ha, zero_add, Nat.cast_mul, Nat.cast_ofNat] at hc
  have h2 : (2 : ZMod s) ≠ 0 := by
    intro h
    have hd : s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 s).mp (by simpa only [Nat.cast_ofNat] using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h3 : (3 : ZMod s) ≠ 0 := by
    intro h
    have hd : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp (by simpa only [Nat.cast_ofNat] using h)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have hy : (Y t : ZMod s) ≠ 0 := by
    simp only [Y, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ h3
  exact (mul_ne_zero h2 hy) hc.symm

theorem order_pair (t : ℕ) (ht : 0 < t) (hl : (L t).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧ 6 * L t ≤ p ∧
      orderOf (3 : ZMod p) = 6 * L t ∧ orderOf (3 : ZMod r) = 6 * L t := by
  obtain ⟨p, r, hp, hr, hp7, hr7, hpa, hrb⟩ := distinct_factor_primes t ht
  have hpord := full_order t p hl hp hp7 (dvd_mul_of_dvd_left hpa _)
  have hrord := full_order t r hl hr hr7 (dvd_mul_of_dvd_right hrb _)
  have hpbound : 6 * L t ≤ p := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have h := orderOf_le_card_univ (x := (3 : ZMod p))
    rw [ZMod.card p, hpord] at h
    exact h
  have hrbound : 6 * L t ≤ r := by
    let _ : NeZero r := ⟨hr.ne_zero⟩
    have h := orderOf_le_card_univ (x := (3 : ZMod r))
    rw [ZMod.card r, hrord] at h
    exact h
  have hne : p ≠ r := by
    intro he
    subst r
    exact factor_primes_distinct t p hp hpa hrb
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p, r, hp, hr, h, hpbound, hpord, hrord⟩
  · exact ⟨r, p, hr, hp, h, hrbound, hrord, hpord⟩

theorem same_order_exclusion (p r : ℕ) (hr : r.Prime) (hpr : p < r)
    (hord : orderOf (3 : ZMod p) = orderOf (3 : ZMod r))
    (b : ℕ) (hb : 0 < b) : (3 ^ b - 1).maxPrimeFac ≠ p := by
  intro he
  have hd : p ∣ 3 ^ b - 1 := he ▸ Nat.maxPrimeFac_dvd
  have hpow : 3 ≤ (3 : ℕ) ^ b := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ b)
    simpa only [pow_one] using h
  have hle : 1 ≤ (3 : ℕ) ^ b := by omega
  have hpzero := (ZMod.natCast_eq_zero_iff (3 ^ b - 1) p).mpr hd
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hpzero
  have hppow := sub_eq_zero.mp hpzero
  have hdiv := orderOf_dvd_of_pow_eq_one hppow
  rw [hord] at hdiv
  have hrpow : (3 : ZMod r) ^ b = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
  have hrd : r ∣ 3 ^ b - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, hrpow, sub_self]
  have hmax := Nat.le_maxPrimeFac (by omega : 3 ^ b - 1 ≠ 0) hr hrd
  rw [he] at hmax
  omega

/-- Complete pure-power reverse variant: infinitely many primes cannot be the
largest prime divisor of any positive power of 3 minus 1. -/
theorem infinite_pure_three_missing :
    {p : ℕ | p.Prime ∧ ∀ b : ℕ, 0 < b → (3 ^ b - 1).maxPrimeFac ≠ p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro C
  have hinf := Nat.infinite_setOfPred_prime_and_eq_mod
    (q := 84) (a := (1 : ZMod 84)) isUnit_one
  obtain ⟨l, hl, hlbig⟩ := hinf.exists_gt (max C 84)
  have hlmod : l % 84 = 1 := by
    have he : (l : ZMod 84) = ((1 : ℕ) : ZMod 84) := by simpa only [Nat.cast_one] using hl.2
    simpa using (ZMod.natCast_eq_natCast_iff' _ _ 84).mp he
  let t := l / 84
  have hL : L t = l := by
    dsimp [L, t]
    have := Nat.mod_add_div l 84
    omega
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨p, r, hp, hr, hpr, hpbound, hpo, hro⟩ :=
    order_pair t ht (hL.symm ▸ hl.1)
  refine ⟨p, ⟨hp, fun b hb => same_order_exclusion p r hr hpr (hpo.trans hro.symm) b hb⟩, ?_⟩
  rw [hL] at hpbound
  omega

/-- Mixed exponent counterexample to transferring a same-order divisibility certificate.
The smaller prime 43 actually is the largest prime factor of 2^3*3^3-1. -/
theorem mixed_falsifier :
    (2 ^ 3 * 3 ^ 3 - 1 : ℕ).maxPrimeFac = 43 ∧
      (2 ^ 3 * 3 ^ 3 : ℕ).maxPrimeFac = 3 ∧
      ¬ (2269 : ℕ) ∣ (2 ^ 3 * 3 ^ 3 - 1 : ℕ) := by decide +kernel

#print axioms split_sum
#print axioms factor_identity
#print axioms factor_bounds
#print axioms factor_residues
#print axioms distinct_factor_primes
#print axioms cyclotomic_relation
#print axioms order_six
#print axioms factor_prime_gt_three
#print axioms full_order
#print axioms factor_primes_distinct
#print axioms order_pair
#print axioms same_order_exclusion
#print axioms infinite_pure_three_missing
#print axioms mixed_falsifier

end Erdos649ReverseThree
