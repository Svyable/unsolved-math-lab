/-
Stack of the certified odd-prime obstruction in PR 173.
The mathematical infinite-prime obstruction is due to Alan Tong (Erdos 649).
The proof below connects quadratic reciprocity and Dirichlet's theorem
to the already checked bounded-prime-factor modular certificate.
-/
import OddPrimeObstruction
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option autoImplicit false
set_option warningAsError true

namespace Erdos649Uniform

/-- A positive natural divisor of a successor gives the signed congruence. -/
theorem successor_congruence {q d : ℕ} (h : d ∣ q + 1) :
    (q : ℤ) ≡ -1 [ZMOD d] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  have hc : (d : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
  simpa only [Nat.cast_add, Nat.cast_one, sub_neg_eq_add] using hc

/-- All primes in the bounded supply are quadratic residues at q. -/
theorem small_prime_jacobi_one {P q p : ℕ} (hp : p.Prime)
    (hpP : p ≤ P) (hM : 8 * primorial P ∣ q + 1) :
    jacobiSym (p : ℤ) q = 1 := by
  have h8 : 8 ∣ q + 1 := dvd_trans (dvd_mul_right 8 (primorial P)) hM
  have h8z := Nat.mod_eq_zero_of_dvd h8
  have h8q : q % 8 = 7 := by omega
  have h4q : q % 4 = 3 := by omega
  have h2q : q % 2 = 1 := by omega
  have hqo : Odd q := Nat.odd_iff.mpr h2q
  by_cases hp2 : p = 2
  · subst p
    change jacobiSym (2 : ℤ) q = 1
    rw [jacobiSym.at_two hqo, ZMod.χ₈_nat_eq_if_mod_eight, h2q, h8q]
    decide
  have hpo := hp.odd_of_ne_two hp2
  have hpM : p ∣ 8 * primorial P :=
    dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr hpP) 8
  have hj : jacobiSym (q : ℤ) p = jacobiSym (-1) p :=
    jacobiSym.mod_left' (successor_congruence (dvd_trans hpM hM))
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hpo) with h1 | h3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hqo,
      hj, jacobiSym.at_neg_one hpo, ZMod.χ₄_nat_one_mod_four h1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 h4q,
      hj, jacobiSym.at_neg_one hpo, ZMod.χ₄_nat_three_mod_four h3]
    decide

/-- Euler's criterion feeds the exact modular lemma from PR 173. -/
theorem small_prime_power_one {P q p : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hpP : p ≤ P) (hM : 8 * primorial P ∣ q + 1) :
    p ^ (q / 2) % q = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hJ := small_prime_jacobi_one hp hpP hM
  have hL : legendreSym q (p : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact hJ
  have hE := legendreSym.eq_pow q (p : ℤ)
  rw [hL] at hE
  have hcast : ((p ^ (q / 2) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    simpa only [Nat.cast_pow, Nat.cast_one, Int.cast_natCast, Int.cast_one] using hE.symm
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
  rwa [Nat.mod_eq_of_lt hq.one_lt] at hm

/-- The negative residue fails the same exponent test. -/
theorem negative_power_not_one {q : ℕ} (hq : q.Prime) (h8q : q % 8 = 7) :
    (q - 1) ^ (q / 2) % q ≠ 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h4q : q % 4 = 3 := by omega
  have hq2 : q ≠ 2 := by omega
  have hneg : ((q - 1 : ℕ) : ZMod q) = -1 := by
    rw [Nat.cast_sub hq.one_lt.le]
    simp
  have hL : legendreSym q (-1) = -1 := by
    rw [legendreSym.at_neg_one hq2, ZMod.χ₄_nat_three_mod_four h4q]
  have hE := legendreSym.eq_pow q (-1)
  rw [hL] at hE
  have hpow : (-1 : ZMod q) ^ (q / 2) = -1 := by simpa using hE.symm
  intro he
  have hmod : (q - 1) ^ (q / 2) % q = 1 % q := by
    rw [he, Nat.mod_eq_of_lt hq.one_lt]
  have hc := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hmod
  rw [Nat.cast_pow, hneg, hpow, Nat.cast_one] at hc
  have hcast : ((q - 1 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [hneg, Nat.cast_one]
    exact hc
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
  rw [Nat.mod_eq_of_lt (by omega : q - 1 < q), Nat.mod_eq_of_lt hq.one_lt] at hm
  omega

/-- One residue class simultaneously excludes every positive P-smooth predecessor. -/
theorem exclude_smooth_class (P q : ℕ) (hq : q.Prime)
    (hM : 8 * primorial P ∣ q + 1) :
    ¬ ∃ n : ℕ, n ≠ 0 ∧ n.maxPrimeFac ≤ P ∧ q ∣ n + 1 := by
  have h8 : 8 ∣ q + 1 := dvd_trans (dvd_mul_right 8 (primorial P)) hM
  have h8z := Nat.mod_eq_zero_of_dvd h8
  exact Erdos649Odd.no_predecessor_of_certificate P (q / 2) q hq.one_lt
    (fun p hp hpP => small_prime_power_one hq hp hpP hM)
    (negative_power_not_one hq (by omega))

/-- A uniform strengthening of the finite certificate: infinitely many primes
simultaneously exclude every positive integer with largest prime factor at most P. -/
theorem infinite_uniform_smooth_exclusion (P : ℕ) :
    {q : ℕ | q.Prime ∧
      ∀ n : ℕ, n ≠ 0 → n.maxPrimeFac ≤ P → ¬ q ∣ n + 1}.Infinite := by
  let M := 8 * primorial P
  have hMpos : 0 < M := Nat.mul_pos (by decide) (primorial_pos P)
  let _ : NeZero M := ⟨hMpos.ne'⟩
  have hinf := Nat.infinite_setOfPred_prime_and_eq_mod
    (q := M) (a := (-1 : ZMod M)) (isUnit_one.neg)
  apply hinf.mono
  intro q hq
  have hcong : (q : ℤ) ≡ -1 [ZMOD M] :=
    (ZMod.intCast_eq_intCast_iff (q : ℤ) (-1) M).mp (by simpa using hq.2)
  have hd : (M : ℤ) ∣ (q : ℤ) + 1 := by
    simpa only [sub_neg_eq_add] using (Int.modEq_iff_dvd.mp hcong.symm)
  have hMd : M ∣ q + 1 := Int.natCast_dvd_natCast.mp (by
    simpa only [Nat.cast_add, Nat.cast_one] using hd)
  refine ⟨hq.1, ?_⟩
  intro n hn hnP hqn
  exact exclude_smooth_class P q hq.1 hMd ⟨n, hn, hnP, hqn⟩

/-- Exact current Formal Conjectures 649 Tong variant. -/
theorem tong (p : ℕ) (hp : p.Prime) :
    {q : ℕ | q.Prime ∧ ¬ ∃ n : ℕ,
      n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q}.Infinite := by
  apply (infinite_uniform_smooth_exclusion p).mono
  intro q hq
  refine ⟨hq.1, ?_⟩
  rintro ⟨n, hn, hs⟩
  have hn0 : n ≠ 0 := by
    intro he
    subst n
    exact hp.ne_zero (by simpa using hn.symm)
  exact hq.2 n hn0 hn.le (hs ▸ Nat.maxPrimeFac_dvd)

/-- Counterexamples with both primes arbitrarily large and distinct. -/
theorem arbitrarily_large_counterexamples (B : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ p < q ∧
      ¬ ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨q, hq, hpq⟩ := (tong p hp).exists_gt p
  exact ⟨p, q, hp, hq.1, by omega, hpq, hq.2⟩

/-- A concrete prime in the simultaneous 3-smooth exclusion class. -/
theorem concrete_class :
    Nat.Prime 47 ∧ 8 * primorial 3 ∣ 47 + 1 := by
  decide +kernel

#print axioms successor_congruence
#print axioms small_prime_jacobi_one
#print axioms small_prime_power_one
#print axioms negative_power_not_one
#print axioms exclude_smooth_class
#print axioms infinite_uniform_smooth_exclusion
#print axioms tong
#print axioms arbitrarily_large_counterexamples
#print axioms concrete_class

end Erdos649Uniform
