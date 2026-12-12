import Mathlib.Tactic

/-!
# Erdős 257 / 153 / 1087 — ranking flip core

Companion to `AUDIT.md` in this directory. Labels there: the three
candidate results are CLAIM / written / unrefereed; nothing here proves
any of them. This file formalizes only the load-bearing finite
interfaces that the ranking turns on:

1. **153 flip lemma (new).** A Sidon set `A ⊆ [0, D]` of size `n`
   satisfies `n^2 ≤ 2D + n`: off-diagonal ordered pairs inject into
   nonzero differences in `[-D, D]`. Combined with Cauchy–Schwarz on
   the sumset gaps this gives the exact finite baseline
   `∑ gaps^2 ≥ 2n^2(n-1)/(n+2)`, i.e. mean squared gap
   `≥ 4n(n-1)/((n+1)(n+2)) → 4` elementarily. The Bendkule claim
   (`liminf ≥ 28.0121689…`, written + certificate replay, not Lean)
   must beat this by the window-stability + Hankel-certificate
   argument; this is the interface that argument has to instantiate.
   Note the elementary baseline is `4`, not `16`: `16` already uses
   the sharp Sidon diameter bound `D ≥ (1-o(1))n^2`.
2. **257 interface.** Prescribed-index prime subprogression: from one
   prime arithmetic progression, the indices `j0 + A0 * u` give primes
   in a progression with step a multiple of `A0`. This is the exact
   shape in which a Green–Tao formalization would be consumed by the
   prime-pair Lambert argument; Green–Tao itself is NOT formalized
   here and its claimed formalization is unverified in this audit.
3. **1087 numerics.** Wan's claimed exponents `17/8` (isosceles) and
   `25/8 = 17/8 + 1` (degenerate quadruples), and `17/8` below the
   Pach–Tardos/Katz–Tardos exponent `2.135862…`. Arithmetic only;
   the geometric proof (polynomial partitioning + bisector energy)
   is written/partial and not formalized.
-/

namespace ErdosRankingFlip

open Finset

/-- Sidon property in sum form: `a + b = c + d` forces `{a, b} = {c, d}`. -/
def IsSidon (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- **153 difference budget.** If `A ⊆ [0, D]` is Sidon with `|A| = n`,
then `n^2 ≤ 2D + n`. Off-diagonal ordered pairs have distinct nonzero
differences in `[-D, D]`, of which there are `2D`. -/
theorem sidon_card_sq_le (A : Finset ℤ) (D : ℕ) (hA : IsSidon A)
    (hsub : ∀ a ∈ A, 0 ≤ a ∧ a ≤ D) :
    A.card * A.card ≤ 2 * D + A.card := by
  classical
  set P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2) with hP
  have hcardP : P.card = A.card * A.card - A.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := A ×ˢ A)
      (fun p => p.1 ≠ p.2)
    have hdiag : ((A ×ˢ A).filter (fun p => ¬ p.1 ≠ p.2)).card = A.card := by
      have heq : (A ×ˢ A).filter (fun p => ¬ p.1 ≠ p.2)
          = A.image (fun a => (a, a)) := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩
          exact ⟨x, hx, rfl, by simpa using hxy⟩
        · rintro ⟨a, ha, rfl, rfl⟩
          exact ⟨⟨ha, ha⟩, by simp⟩
      rw [heq, Finset.card_image_of_injective]
      intro x y h
      exact (Prod.mk.injEq ..).mp h |>.1
    rw [Finset.card_product] at hsplit
    have hPcard : P.card
        = ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card := rfl
    omega
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) P := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hdiff
    rw [hP] at hp hq
    simp only [Finset.mem_coe, mem_filter, mem_product] at hp hq
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    obtain ⟨⟨hc, hd⟩, hcd⟩ := hq
    simp only at hdiff
    have hsum : a + d = c + b := by linarith
    rcases hA a ha d hd c hc b hb hsum with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · exact absurd h1 hab
  have hmaps : ∀ p ∈ P, p.1 - p.2 ∈ (Finset.Icc (-(D : ℤ)) D).erase 0 := by
    rintro ⟨a, b⟩ hp
    simp only [hP, mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    obtain ⟨ha0, haD⟩ := hsub a ha
    obtain ⟨hb0, hbD⟩ := hsub b hb
    simp only [mem_erase, mem_Icc, ne_eq, sub_eq_zero]
    constructor
    · exact fun h => hab h
    · constructor <;> linarith
  have hle := Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.1 - p.2)
    hmaps hinj
  have htarget : ((Finset.Icc (-(D : ℤ)) D).erase 0).card = 2 * D := by
    rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
    simp
    omega
  rw [hcardP, htarget] at hle
  have hpos : A.card ≤ A.card * A.card := Nat.le_mul_self _
  omega

/-- Cauchy–Schwarz on gaps: if the gaps sum to `2D` over `m` gaps,
`(2D)^2 ≤ m * ∑ gaps^2`. -/
theorem gap_sq_sum_ge {ι : Type*} (s : Finset ι) (d : ι → ℝ) (D : ℝ)
    (hsum : ∑ i ∈ s, d i = 2 * D) :
    (2 * D) ^ 2 ≤ s.card * ∑ i ∈ s, (d i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) d
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rwa [hsum] at h

/-- **153 exact finite baseline.** With `n ≥ 2`, gap count
`m = (n+2)(n-1)/2` (i.e. `t - 1` for `t = n(n+1)/2` sumset elements),
gaps summing to `2D`, and the difference budget `n(n-1) ≤ 2D`,
the squared-gap sum is at least `2n^2(n-1)/(n+2)`. Dividing by
`t = n(n+1)/2` gives mean squared gap `≥ 4n(n-1)/((n+1)(n+2))`. -/
theorem gap_sq_sum_baseline {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (n D : ℝ) (hn : 2 ≤ n)
    (hcard : (s.card : ℝ) = (n + 2) * (n - 1) / 2)
    (hsum : ∑ i ∈ s, d i = 2 * D)
    (hbudget : n * (n - 1) ≤ 2 * D) :
    2 * n ^ 2 * (n - 1) / (n + 2) ≤ ∑ i ∈ s, (d i) ^ 2 := by
  have hmpos : (0 : ℝ) < s.card := by
    rw [hcard]
    have h1 : (0 : ℝ) < n - 1 := by linarith
    have h2 : (0 : ℝ) < n + 2 := by linarith
    positivity
  have hcs := gap_sq_sum_ge s d D hsum
  rw [hcard] at hcs
  have hnn : (0 : ℝ) ≤ n * (n - 1) := by
    apply mul_nonneg <;> linarith
  have hsq : (n * (n - 1)) ^ 2 ≤ (2 * D) ^ 2 :=
    pow_le_pow_left₀ hnn hbudget 2
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 2)]
  have hmul : (n + 2) * (n - 1) / 2 * (2 * n ^ 2 * (n - 1))
      = (n + 2) * (n * (n - 1)) ^ 2 := by ring
  nlinarith [hcs, hsq, hmpos, sq_nonneg (n * (n - 1))]

/-- **257 Green–Tao interface.** From a prime progression
`a + d * j` (`j < k`), prescribed indices `j0 + A0 * u` (all `< k`)
are prime terms of the subprogression with step `d * A0`, a multiple
of `A0`. Consuming a Green–Tao formalization in the Lambert argument
needs exactly this shape (plus largeness bookkeeping, not here). -/
theorem prime_subprogression {a d A0 j0 k : ℕ}
    (hprime : ∀ j < k, Nat.Prime (a + d * j))
    {u : ℕ} (hu : j0 + A0 * u < k) :
    Nat.Prime ((a + d * j0) + (d * A0) * u) := by
  have h := hprime (j0 + A0 * u) hu
  have heq : a + d * (j0 + A0 * u) = (a + d * j0) + (d * A0) * u := by ring
  rwa [heq] at h

/-- **1087 exponent numerics.** Wan's claimed isosceles exponent
`17/8` beats the Pach–Tardos/Katz–Tardos exponent `2.135862…`, and
the degenerate-quadruple exponent is `25/8 = 17/8 + 1`. -/
theorem wan_exponents :
    (17 : ℚ) / 8 < 2135862 / 1000000 ∧ (25 : ℚ) / 8 = 17 / 8 + 1 := by
  norm_num

#print axioms sidon_card_sq_le
#print axioms gap_sq_sum_baseline
#print axioms prime_subprogression
#print axioms wan_exponents

end ErdosRankingFlip
