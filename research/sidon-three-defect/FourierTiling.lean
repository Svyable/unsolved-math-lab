module

public import Mathlib

/-!
# A Fourier tiling lemma for pairs of Sidon sets

Let `L R ⊆ [0, h]` be Sidon sets of the same size `m` whose positive
difference sets are disjoint. Then `Δ(L) ∪ Δ(R)` cannot cover `[1, h]`:
it misses at least `(2h+1)/(3π) - m + 1/2` values. Equivalently

    |Δ(L) ∪ Δ(R)| ≤ h - (2h+1)/(3π) + m - 1/2.

The proof is one Dirichlet frequency: at `θ = 3π/(2h+1)` the sum
`∑_{d=1}^h cos(dθ)` is about `-(2/(3π))h`, while
`|L(ζ)|² + |R(ζ)|² ≥ 0` for `ζ = e^{iθ}` forces the two difference sets
to leave that many values uncovered.

Written proof and numeric verification: `FOURIER-TILING.md`,
`fourier_ledger.py` (exhaustive to `h ≤ 15`, random pairs to `h = 5000`,
Singer sets). This file is the Lean formalization of the same lemma.
-/

@[expose] public section

namespace FourierTiling

open Finset Real

/-- Positive differences of a finite set of integers. -/
noncomputable def posDiff (S : Finset ℤ) : Finset ℤ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2 - p.1

/-- The double cosine sum is a sum of two squares, hence nonnegative. -/
theorem double_sum_eq_sq {S : Finset ℤ} {θ : ℝ} :
    ∑ x ∈ S, ∑ y ∈ S, Real.cos (((x - y : ℤ) : ℝ) * θ)
      = (∑ x ∈ S, Real.cos ((x : ℝ) * θ)) ^ 2
        + (∑ x ∈ S, Real.sin ((x : ℝ) * θ)) ^ 2 := by
  have key : ∀ x y : ℤ, Real.cos (((x - y : ℤ) : ℝ) * θ)
      = Real.cos ((x : ℝ) * θ) * Real.cos ((y : ℝ) * θ)
        + Real.sin ((x : ℝ) * θ) * Real.sin ((y : ℝ) * θ) := by
    intro x y
    have h1 : ((x - y : ℤ) : ℝ) * θ = (x : ℝ) * θ - (y : ℝ) * θ := by
      push_cast; ring
    rw [h1, Real.cos_sub]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => key x y))]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, pow_two, pow_two]

/-- The Dirichlet sum at the negative-lobe frequency, over `range`. -/
theorem dirichlet_range_le {h : ℕ} (hh : 1 ≤ h) :
    ∑ d ∈ Finset.range h,
        Real.cos (((d : ℝ) + 1) * (3 * Real.pi / (2 * (h : ℝ) + 1)))
      ≤ -((2 * (h : ℝ) + 1) / (3 * Real.pi)) - 1 / 2 := by
  set θ : ℝ := 3 * Real.pi / (2 * (h : ℝ) + 1) with hθ
  have hpos : (0 : ℝ) < 2 * (h : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  have hne : (2 * (h : ℝ) + 1) ≠ 0 := ne_of_gt hpos
  have hθpos : 0 < θ := by rw [hθ]; positivity
  -- Note `θ < π` is false at `h = 1` (there `θ = π`); only `θ ≤ π` is needed.
  have hθle : θ ≤ Real.pi := by
    rw [hθ, div_le_iff₀ hpos]
    have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    nlinarith [hpi]
  -- One telescoping step.
  have tele : ∀ d : ℕ, Real.sin (((d : ℝ) + 3 / 2) * θ)
        - Real.sin (((d : ℝ) + 1 / 2) * θ)
      = 2 * Real.sin (θ / 2) * Real.cos (((d : ℝ) + 1) * θ) := by
    intro d
    have e1 : ((d : ℝ) + 3 / 2) * θ = ((d : ℝ) + 1) * θ + θ / 2 := by ring
    have e2 : ((d : ℝ) + 1 / 2) * θ = ((d : ℝ) + 1) * θ - θ / 2 := by ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    ring
  -- Telescoped sum, by induction.
  have htele : ∀ n : ℕ, 2 * Real.sin (θ / 2)
        * (∑ d ∈ Finset.range n, Real.cos (((d : ℝ) + 1) * θ))
      = Real.sin (((n : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.sum_range_zero, Nat.cast_zero, mul_zero, zero_add]
      rw [show (1 / 2 : ℝ) * θ = θ / 2 by ring, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.mul_add, ih]
      have hcast : (((n + 1 : ℕ) : ℝ) + 1 / 2) = (n : ℝ) + 3 / 2 := by
        push_cast; ring
      rw [hcast, ← tele n]
      ring
  have hval : ((h : ℝ) + 1 / 2) * θ = 3 * Real.pi / 2 := by
    rw [hθ]
    field_simp
    ring
  have hsin : Real.sin (((h : ℝ) + 1 / 2) * θ) = -1 := by
    rw [hval]
    have e : (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_two]
  have hspos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith : (0:ℝ) < θ / 2)
      (by linarith [Real.pi_pos, hθle] : θ / 2 < Real.pi)
  have hsle : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith : (0:ℝ) ≤ θ / 2)
  have hs2 : (0:ℝ) < 2 * Real.sin (θ / 2) := by linarith
  have hsne : (2:ℝ) * Real.sin (θ / 2) ≠ 0 := ne_of_gt hs2
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmain := htele h
  rw [hsin] at hmain
  -- Hence the range sum equals `(-1 - sin(θ/2)) / (2 sin(θ/2))`.
  have hSeq : (∑ d ∈ Finset.range h, Real.cos (((d : ℝ) + 1) * θ))
      = (-1 - Real.sin (θ / 2)) / (2 * Real.sin (θ / 2)) := by
    rw [eq_div_iff (ne_of_gt hs2)]
    have hcomm : (∑ d ∈ Finset.range h, Real.cos (((d : ℝ) + 1) * θ))
        * (2 * Real.sin (θ / 2))
      = 2 * Real.sin (θ / 2)
        * (∑ d ∈ Finset.range h, Real.cos (((d : ℝ) + 1) * θ)) := by ring
    rw [hcomm]; exact hmain
  have hsplit : (-1 - Real.sin (θ / 2)) / (2 * Real.sin (θ / 2))
      = -1 / (2 * Real.sin (θ / 2)) - 1 / 2 := by
    field_simp
    ring
  have h1 : (1:ℝ) / θ ≤ 1 / (2 * Real.sin (θ / 2)) :=
    one_div_le_one_div_of_le hs2 (by linarith : 2 * Real.sin (θ / 2) ≤ θ)
  have hθinv : (1:ℝ) / θ = (2 * (h : ℝ) + 1) / (3 * Real.pi) := by
    rw [hθ]
    field_simp
    ring
  rw [hSeq, hsplit]
  have h2 : (2 * (h : ℝ) + 1) / (3 * Real.pi) ≤ 1 / (2 * Real.sin (θ / 2)) := by
    rw [← hθinv]; exact h1
  linarith

/-- The Dirichlet sum at the negative-lobe frequency, over `Icc 1 h` in `ℕ`. -/
theorem dirichlet_Icc_le {h : ℕ} (hh : 1 ≤ h) :
    ∑ d ∈ Finset.Icc 1 h,
        Real.cos ((d : ℝ) * (3 * Real.pi / (2 * (h : ℝ) + 1)))
      ≤ -((2 * (h : ℝ) + 1) / (3 * Real.pi)) - 1 / 2 := by
  have hsum : ∑ d ∈ Finset.Icc 1 h,
        Real.cos ((d : ℝ) * (3 * Real.pi / (2 * (h : ℝ) + 1)))
      = ∑ d ∈ Finset.range h,
        Real.cos (((d : ℝ) + 1) * (3 * Real.pi / (2 * (h : ℝ) + 1))) := by
    rw [Finset.sum_Icc_eq_sum_range]
    have hcast : h + 1 - 1 = h := by omega
    rw [hcast]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    push_cast; ring
  rw [hsum]
  exact dirichlet_range_le hh

/-- The double cosine sum, rewritten via the positive differences. -/
theorem double_sum_eq {S : Finset ℤ} {θ : ℝ}
    (sidon : ∀ x₁ y₁ x₂ y₂ : ℤ, x₁ ∈ S → y₁ ∈ S → x₂ ∈ S → y₂ ∈ S →
      x₁ ≠ y₁ → x₂ ≠ y₂ → y₁ - x₁ = y₂ - x₂ → x₁ = x₂ ∧ y₁ = y₂) :
    ∑ x ∈ S, ∑ y ∈ S, Real.cos (((x - y : ℤ) : ℝ) * θ)
      = (S.card : ℝ) + 2 * ∑ d ∈ posDiff S, Real.cos ((d : ℝ) * θ) := by
  rw [← Finset.sum_product]
  have hsplit : ∑ p ∈ S ×ˢ S, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
      = ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 = p.2),
          Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
        + ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
          Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  -- Diagonal: each term is `cos 0 = 1`, and there are `|S|` of them.
  have hdiag : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 = p.2),
        Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) = (S.card : ℝ) := by
    have hcard : ((S ×ˢ S).filter fun p => p.1 = p.2).card = S.card := by
      apply Finset.card_bij (fun x _ => (x, x))
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩
      · intro a _ b _ hab
        exact (Prod.mk.injEq a a b b).mp hab |>.1
      · intro p hp
        obtain ⟨hpm, hpp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, _⟩ := Finset.mem_product.mp hpm
        exact ⟨p.1, hp1, Prod.ext rfl hpp⟩
    have hone : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 = p.2),
        Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) = 1 := by
      intro p hp
      obtain ⟨_, hpp⟩ := Finset.mem_filter.mp hp
      have hzero : ((p.1 - p.2 : ℤ) : ℝ) * θ = 0 := by
        rw [sub_eq_zero.mpr hpp]; simp
      rw [hzero, Real.cos_zero]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  -- Off-diagonal: split into `p.1 < p.2` and `p.1 > p.2`.
  have hoff : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
        Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
      = 2 * ∑ d ∈ posDiff S, Real.cos ((d : ℝ) * θ) := by
    have hunion : (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
        = (S ×ˢ S).filter (fun p => p.1 < p.2)
          ∪ (S ×ˢ S).filter (fun p => p.1 > p.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne⟩
        rcases lt_trichotomy a b with h | h | h
        · exact Or.inl ⟨⟨ha, hb⟩, h⟩
        · exact absurd h hne
        · exact Or.inr ⟨⟨ha, hb⟩, h⟩
      · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
        · exact ⟨⟨ha, hb⟩, ne_of_lt h⟩
        · exact ⟨⟨ha, hb⟩, ne_of_gt h⟩
    have hdisj : Disjoint ((S ×ˢ S).filter (fun p => p.1 < p.2))
        ((S ×ˢ S).filter (fun p => p.1 > p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp1
      obtain ⟨_, hgt⟩ := Finset.mem_filter.mp hp2
      exact absurd hlt (not_lt_of_gt hgt)
    rw [hunion, Finset.sum_union hdisj]
    -- The `p.1 < p.2` part is the sum over `posDiff S`.
    have hlt : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
          Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
        = ∑ d ∈ posDiff S, Real.cos ((d : ℝ) * θ) := by
      have hcos : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
          Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
            = Real.cos (((p.2 - p.1 : ℤ) : ℝ) * θ) := by
        intro p _
        have hneg : ((p.1 - p.2 : ℤ) : ℝ) * θ
            = -(((p.2 - p.1 : ℤ) : ℝ) * θ) := by push_cast; ring
        rw [hneg, Real.cos_neg]
      rw [Finset.sum_congr rfl hcos]
      rw [show posDiff S
          = ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2 - p.1 from rfl,
        ← Finset.sum_image]
      intro p hp q hq hpq
      obtain ⟨hpm, hplt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqm, hqlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqm
      have hsd := sidon p.1 p.2 q.1 q.2 hp1 hp2 hq1 hq2
        (ne_of_lt hplt) (ne_of_lt hqlt) hpq
      exact Prod.ext hsd.1 hsd.2
    -- The `p.1 > p.2` part equals the `p.1 < p.2` part, by swapping.
    have hgt : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 > p.2),
          Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
        = ∑ d ∈ posDiff S, Real.cos ((d : ℝ) * θ) := by
      have hswap : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 > p.2),
            Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
          = ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
            Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) := by
        apply Finset.sum_bij (fun p _ => (p.2, p.1))
        · intro p hp
          obtain ⟨hpm, hgt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hgt⟩
        · intro p _ q _ hab
          exact Prod.ext (by simpa using congrArg Prod.snd hab)
            (by simpa using congrArg Prod.fst hab)
        · intro p hp
          obtain ⟨hpm, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm
          exact ⟨(p.2, p.1),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩,
            by simp⟩
        · intro p _
          show Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
            = Real.cos (((p.2 - p.1 : ℤ) : ℝ) * θ)
          have hneg : ((p.1 - p.2 : ℤ) : ℝ) * θ
              = -(((p.2 - p.1 : ℤ) : ℝ) * θ) := by push_cast; ring
          rw [hneg, Real.cos_neg]
      rw [hswap, hlt]
    rw [hlt, hgt]
    ring
  rw [hdiag, hoff]

/-- The two-set Fourier tiling lemma. -/
theorem two_set_tiling {h m : ℕ} (hh : 1 ≤ h) {L R : Finset ℤ}
    (hL : L ⊆ Finset.Icc 0 (h : ℤ)) (hR : R ⊆ Finset.Icc 0 (h : ℤ))
    (hmL : L.card = m) (hmR : R.card = m)
    (sidonL : ∀ x₁ y₁ x₂ y₂ : ℤ, x₁ ∈ L → y₁ ∈ L → x₂ ∈ L → y₂ ∈ L →
      x₁ ≠ y₁ → x₂ ≠ y₂ → y₁ - x₁ = y₂ - x₂ → x₁ = x₂ ∧ y₁ = y₂)
    (sidonR : ∀ x₁ y₁ x₂ y₂ : ℤ, x₁ ∈ R → y₁ ∈ R → x₂ ∈ R → y₂ ∈ R →
      x₁ ≠ y₁ → x₂ ≠ y₂ → y₁ - x₁ = y₂ - x₂ → x₁ = x₂ ∧ y₁ = y₂)
    (hdisj : Disjoint (posDiff L) (posDiff R)) :
    ((posDiff L ∪ posDiff R).card : ℝ)
      ≤ (h : ℝ) - (2 * (h : ℝ) + 1) / (3 * Real.pi) + (m : ℝ) - 1 / 2 := by
  set θ : ℝ := 3 * Real.pi / (2 * (h : ℝ) + 1) with hθ
  -- Nonnegativity of the two double sums.
  have hnn : (0:ℝ) ≤ (∑ x ∈ L, ∑ y ∈ L, Real.cos (((x - y : ℤ) : ℝ) * θ))
      + (∑ x ∈ R, ∑ y ∈ R, Real.cos (((x - y : ℤ) : ℝ) * θ)) := by
    have h1 := double_sum_eq_sq (S := L) (θ := θ)
    have h2 := double_sum_eq_sq (S := R) (θ := θ)
    rw [h1, h2]
    positivity
  -- Rewrite each double sum via its positive differences.
  have hL2 := double_sum_eq (S := L) (θ := θ) sidonL
  have hR2 := double_sum_eq (S := R) (θ := θ) sidonR
  rw [hmL] at hL2
  rw [hmR] at hR2
  -- The two difference sums combine over the union.
  have hunion_sum : (∑ d ∈ posDiff L, Real.cos ((d : ℝ) * θ))
      + (∑ d ∈ posDiff R, Real.cos ((d : ℝ) * θ))
      = ∑ d ∈ posDiff L ∪ posDiff R, Real.cos ((d : ℝ) * θ) :=
    (Finset.sum_union hdisj).symm
  -- Every positive difference of `L` (resp. `R`) lies in `[1, h]`.
  have hmem : ∀ {S : Finset ℤ}, S ⊆ Finset.Icc 0 (h : ℤ) →
      ∀ d ∈ posDiff S, d ∈ Finset.Icc 1 (h : ℤ) := by
    intro S hS d hd
    rw [show posDiff S
        = ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2 - p.1 from rfl] at hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hpm, hplt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm
    have h1 := hS hp1
    have h2 := hS hp2
    rw [Finset.mem_Icc] at h1 h2 ⊢
    omega
  have hUsub : posDiff L ∪ posDiff R ⊆ Finset.Icc 1 (h : ℤ) := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact hmem hL d hd
    · exact hmem hR d hd
  have hcardIcc : (Finset.Icc (1:ℤ) (h:ℤ)).card = h := by
    rw [Int.card_Icc]
    simp
  have hcardU : (posDiff L ∪ posDiff R).card ≤ h := by
    calc (posDiff L ∪ posDiff R).card
        ≤ (Finset.Icc (1:ℤ) (h:ℤ)).card := Finset.card_le_card hUsub
      _ = h := hcardIcc
  -- Split the full `[1, h]` cosine sum into the union and its complement.
  have hsplit : (∑ d ∈ Finset.Icc (1:ℤ) (h:ℤ), Real.cos ((d : ℝ) * θ))
      = (∑ d ∈ posDiff L ∪ posDiff R, Real.cos ((d : ℝ) * θ))
        + (∑ d ∈ Finset.Icc (1:ℤ) (h:ℤ) \ (posDiff L ∪ posDiff R),
          Real.cos ((d : ℝ) * θ)) :=
    (Finset.sum_sdiff hUsub).symm.trans (add_comm _ _)
  -- The complement contributes at least `-(h - |U|)`, since `cos ≥ -1`.
  have hcomp : (-((h : ℝ) - ((posDiff L ∪ posDiff R).card : ℝ)))
      ≤ ∑ d ∈ Finset.Icc (1:ℤ) (h:ℤ) \ (posDiff L ∪ posDiff R),
        Real.cos ((d : ℝ) * θ) := by
    have hle : (∑ _d ∈ Finset.Icc (1:ℤ) (h:ℤ) \ (posDiff L ∪ posDiff R), (-1:ℝ))
        ≤ ∑ d ∈ Finset.Icc (1:ℤ) (h:ℤ) \ (posDiff L ∪ posDiff R),
          Real.cos ((d : ℝ) * θ) :=
      Finset.sum_le_sum (fun d _ => Real.neg_one_le_cos d)
    rw [Finset.sum_const, Finset.card_sdiff hUsub, hcardIcc, nsmul_eq_mul,
      Nat.cast_sub hcardU, mul_neg, mul_one] at hle
    exact hle
  -- The full `[1, h]` cosine sum: convert the `ℤ`-indexed sum to the `ℕ` one.
  have hcast_sum : (∑ d ∈ Finset.Icc (1:ℤ) (h:ℤ), Real.cos ((d : ℝ) * θ))
      = ∑ d ∈ Finset.Icc 1 h, Real.cos ((d : ℝ) * θ) := by
    have himg : (Finset.Icc 1 h).image (fun n : ℕ => (n : ℤ))
        = Finset.Icc (1:ℤ) (h:ℤ) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · intro hx
        exact ⟨x.toNat, ⟨by omega, by omega⟩,
          Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ x)⟩
    rw [← himg,
      Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Int.cast_natCast]
  have hdir : (∑ d ∈ Finset.Icc (1:ℤ) (h:ℤ), Real.cos ((d : ℝ) * θ))
      ≤ -((2 * (h : ℝ) + 1) / (3 * Real.pi)) - 1 / 2 := by
    rw [hcast_sum, ← hθ]
    exact dirichlet_Icc_le hh
  -- Combine: `0 ≤ 2m + 2Σ_U` and `Σ_U ≤ Σ_[1,h] + (h - |U|)` give the bound.
  linarith [hnn, hL2, hR2, hunion_sum, hsplit, hcomp, hdir]

#print axioms two_set_tiling

end FourierTiling
