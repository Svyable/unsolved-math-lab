module

public import SidonGap
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

namespace Erdos156MomentDeficit

/-! The asymptotic passage is uniform in the maximal set, not merely valid
along a sequence of minimizers. All arithmetic is rational, and the cutoff
is explicit. The rational threshold theorem expresses the liminf lower
bound without needing topology or existence of minimizers. -/

/-- Scalar elimination of the quadratic error in the finite covering gap. -/
theorem cubic_gap_eventual_scalar (k n m : ℚ)
    (hk : 1 ≤ k) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hlarge : 4800 * k * (14400 * k) ^ 2 ≤ n)
    (hgap : 2400 * (n - 2 * m ^ 2) < 1199 * max (2 * n) (m ^ 3)) :
    (2400 * k - 1) * n < 1199 * k * m ^ 3 := by
  have hkpos : 0 < k := by linarith only [hk]
  by_contra h
  have hb : 1199 * k * m ^ 3 ≤ (2400 * k - 1) * n := le_of_not_gt h
  have hkn := mul_nonneg hkpos.le hn
  have hs : k * m ^ 3 ≤ k * (3 * n) := by
    nlinarith only [hb, hkn, hn]
  have hc : m ^ 3 ≤ 3 * n := by
    by_contra hbad
    have hstrict := mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hkpos
    exact (not_lt_of_ge hs) hstrict
  have hcost : 4800 * k * m ^ 2 ≤ n := by
    rcases le_total (14400 * k) m with hbig | hsmall
    · have hprod := mul_le_mul_of_nonneg_right hbig (sq_nonneg m)
      nlinarith only [hprod, hc]
    · have hcut : 0 ≤ 14400 * k := by linarith only [hk]
      have hsquare := mul_le_mul hsmall hsmall hm hcut
      have hscale : 0 ≤ 4800 * k := by linarith only [hk]
      have hprod := mul_le_mul_of_nonneg_left hsquare hscale
      nlinarith only [hprod, hlarge]
  rcases le_total (2 * n) (m ^ 3) with hmax | hmax
  · rw [max_eq_right hmax] at hgap
    have hscaled := mul_lt_mul_of_pos_left hgap hkpos
    nlinarith only [hscaled, hb, hcost]
  · rw [max_eq_left hmax] at hgap
    have hscaled := mul_lt_mul_of_pos_left hgap hkpos
    have hkn' := mul_le_mul_of_nonneg_right hk hn
    nlinarith only [hscaled, hcost, hkn', hn]

/-- Explicit finite cutoff for the coefficient (2400 - 1/k)/1199. -/
theorem maximalStrongSidon_eventual_explicit
    (k N : ℕ) (A : Finset ℤ) (hk : 1 ≤ k) (hN : 100 ≤ N)
    (hlarge : 4800 * k * (14400 * k) ^ 2 ≤ N)
    (hA : MaximalStrongSidon (N : ℤ) A) :
    (2400 * (k : ℚ) - 1) * (N : ℚ) <
      1199 * (k : ℚ) * (A.card : ℚ) ^ 3 := by
  apply cubic_gap_eventual_scalar (k : ℚ) (N : ℚ) (A.card : ℚ)
  · exact_mod_cast hk
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact_mod_cast hlarge
  · exact maximalStrongSidon_finite_gap N A hN hA

/-- Uniform asymptotic lower-bound statement: every rational coefficient
strictly below 2400/1199 is eventually exceeded by every maximal strong Sidon
set's cubed cardinality divided by the interval size. -/
theorem maximalStrongSidon_eventual_lower (c : ℚ)
    (hc : c < 2400 / 1199) :
    ∃ B : ℕ, ∀ N : ℕ, B ≤ N → ∀ A : Finset ℤ,
      MaximalStrongSidon (N : ℤ) A →
      c * (N : ℚ) < (A.card : ℚ) ^ 3 := by
  let d : ℚ := 2400 - 1199 * c
  have hd : 0 < d := by dsimp [d]; linarith only [hc]
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℚ) (1 / d))
  have hkone : (1 : ℚ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hkNat : 1 ≤ k := by exact_mod_cast hkone.le
  have hkpos : (0 : ℚ) < k := by linarith only [hkone]
  have hkd : 1 / d < (k : ℚ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hmul : 1 < (k : ℚ) * d := (div_lt_iff₀ hd).mp hkd
  have hcoef : 1199 * (k : ℚ) * c < 2400 * (k : ℚ) - 1 := by
    dsimp [d] at hmul
    nlinarith only [hmul]
  refine ⟨100 + 4800 * k * (14400 * k) ^ 2, ?_⟩
  intro N hN A hA
  have h100 : 100 ≤ N := by omega
  have hlarge : 4800 * k * (14400 * k) ^ 2 ≤ N := by omega
  have hg := maximalStrongSidon_eventual_explicit k N A hkNat h100 hlarge hA
  have hNq : (0 : ℚ) ≤ N := Nat.cast_nonneg _
  have hcoefN := mul_le_mul_of_nonneg_right hcoef.le hNq
  have hscaled : (1199 * (k : ℚ)) * (c * (N : ℚ)) <
      (1199 * (k : ℚ)) * (A.card : ℚ) ^ 3 := by
    nlinarith only [hg, hcoefN]
  by_contra hbad
  have hrev := mul_le_mul_of_nonneg_left (le_of_not_gt hbad)
    (by linarith only [hkpos] : 0 ≤ (1199 : ℚ) * (k : ℚ))
  exact (not_lt_of_ge hrev) hscaled

/-- A concrete strict constant improvement, with no unspecified cutoff. -/
theorem maximalStrongSidon_explicit_strict_two
    (N : ℕ) (A : Finset ℤ)
    (hN : 995328000000 ≤ N)
    (hA : MaximalStrongSidon (N : ℤ) A) :
    2399 * (N : ℚ) < 1199 * (A.card : ℚ) ^ 3 := by
  have hg := maximalStrongSidon_eventual_explicit 1 N A
    (by decide) (by omega) (by norm_num; omega) hA
  norm_num at hg
  exact hg

end Erdos156MomentDeficit
