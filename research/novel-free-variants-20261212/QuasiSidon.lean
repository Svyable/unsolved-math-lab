import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite separated-block mechanism for Erdős 840

This file formalizes finite consequences of explicit block data. It does not assert
an asymptotic construction, literature novelty, or resolution of Erdős problem 840.
The hypotheses are decidable local certificates: Sidon addresses, coprime steps,
and step bounds. Cross-block injectivity and its exact cardinality are conclusions.
-/
namespace NovelVariants.QuasiSidon

/-- An indexed list of addresses has no nontrivial two-term sum collisions.
Repeated summands are included. -/
def SidonAddresses {t : ℕ} (b : Fin t → ℕ) : Prop :=
  ∀ i j u v, b i + b j = b u + b v →
    (i = u ∧ j = v) ∨ (i = v ∧ j = u)

/-- A short pair of progressions with coprime steps has unique cross-sums. -/
theorem coprime_short_sum_injective {k p q x y u v : ℕ}
    (hk : 0 < k) (hp : k ≤ p) (hq : k ≤ q)
    (hcop : Nat.Coprime p q)
    (hx : x < k) (hy : y < k) (hu : u < k) (hv : v < k)
    (heq : x * p + y * q = u * p + v * q) :
    x = u ∧ y = v := by
  have hp0 : 0 < p := lt_of_lt_of_le hk hp
  have hq0 : 0 < q := lt_of_lt_of_le hk hq
  have heqZ : (x : ℤ) * p + (y : ℤ) * q = (u : ℤ) * p + (v : ℤ) * q := by
    exact_mod_cast heq
  have hdiv : (q : ℤ) ∣ ((x : ℤ) - u) * p := by
    refine ⟨(v : ℤ) - y, ?_⟩
    nlinarith
  have hgcd : Int.gcd (q : ℤ) p = 1 := by
    simpa using hcop.symm
  have hdiv' : (q : ℤ) ∣ ((x : ℤ) - u) :=
    Int.dvd_of_dvd_mul_left_of_gcd_one hdiv hgcd
  obtain ⟨z, hz⟩ := hdiv'
  have hxZ : (x : ℤ) < k := by exact_mod_cast hx
  have huZ : (u : ℤ) < k := by exact_mod_cast hu
  have hqZ : (k : ℤ) ≤ q := by exact_mod_cast hq
  have hq0Z : 0 < (q : ℤ) := by exact_mod_cast hq0
  have hz0 : z = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hz1 : z ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left hz1 (le_of_lt hq0Z)
      nlinarith [Int.natCast_nonneg x, Int.natCast_nonneg u]
    · have hz1 : 1 ≤ z := by omega
      have := mul_le_mul_of_nonneg_left hz1 (le_of_lt hq0Z)
      nlinarith [Int.natCast_nonneg x, Int.natCast_nonneg u]
  rw [hz0, mul_zero] at hz
  have hxu : x = u := by omega
  have hyv : y = v := by
    subst u
    nlinarith
  exact ⟨hxu, hyv⟩

/-- The actual scale in the compact construction. -/
def scale (k : ℕ) : ℕ := 4 * k * k + 1

/-- Points of the block construction, including the harmless positive translation. -/
def point {t k : ℕ} (b p : Fin t → ℕ) (i : Fin t) (j : Fin k) : ℕ :=
  1 + scale k * b i + j.val * p i

/-- The entire low digit of a sum lies below the scale. -/
theorem local_sum_lt_scale {k p q x y : ℕ}
    (hp : p ≤ 2 * k) (hq : q ≤ 2 * k) (hx : x < k) (hy : y < k) :
    2 + x * p + y * q < scale k := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le x) hx
  have hx' : x + 1 ≤ k := hx
  have hy' : y + 1 ≤ k := hy
  have hxp : x * p ≤ x * (2 * k) := Nat.mul_le_mul_left x hp
  have hyq : y * q ≤ y * (2 * k) := Nat.mul_le_mul_left y hq
  have hxk : (x + 1) * (2 * k) ≤ k * (2 * k) := Nat.mul_le_mul_right (2 * k) hx'
  have hyk : (y + 1) * (2 * k) ≤ k * (2 * k) := Nat.mul_le_mul_right (2 * k) hy'
  unfold scale
  nlinarith

/-- Dividing the sum of two constructed points recovers the address sum. -/
theorem sum_div_scale {t k : ℕ} (b p : Fin t → ℕ)
    (hupper : ∀ i, p i ≤ 2 * k) (i h : Fin t) (j l : Fin k) :
    (point b p i j + point b p h l) / scale k = b i + b h := by
  have hr := local_sum_lt_scale (hupper i) (hupper h) j.isLt l.isLt
  have hscale : 0 < scale k := by unfold scale; omega
  have heq : point b p i j + point b p h l =
      (2 + j.val * p i + l.val * p h) + (b i + b h) * scale k := by
    simp only [point, Nat.add_mul, Nat.mul_comm]
    omega
  rw [heq, Nat.add_mul_div_right _ _ hscale, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Canonically oriented pairs of distinct blocks, with local coordinates. -/
def crossIndices (t k : ℕ) : Finset ((Fin t × Fin t) × (Fin k × Fin k)) :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun z : Fin t × Fin t => z.1 < z.2)) ×ˢ
    (Finset.univ ×ˢ Finset.univ)

/-- The cross-block sum associated to a canonical index. -/
def crossValue {t k : ℕ} (b p : Fin t → ℕ)
    (z : (Fin t × Fin t) × (Fin k × Fin k)) : ℕ :=
  point b p z.1.1 z.2.1 + point b p z.1.2 z.2.2

/-- No cross-block sums collide, proved from the address and step certificates. -/
theorem crossValue_injOn {t k : ℕ} (b p : Fin t → ℕ)
    (hk : 0 < k) (haddr : SidonAddresses b)
    (hlower : ∀ i, k ≤ p i) (hupper : ∀ i, p i ≤ 2 * k)
    (hcop : ∀ i h, i ≠ h → Nat.Coprime (p i) (p h)) :
    Set.InjOn (crossValue (k := k) b p) (↑(crossIndices t k) : Set _) := by
  intro z hz w hw heq
  have hzlt : z.1.1 < z.1.2 := by simpa [crossIndices] using hz
  have hwlt : w.1.1 < w.1.2 := by simpa [crossIndices] using hw
  have hab : b z.1.1 + b z.1.2 = b w.1.1 + b w.1.2 := by
    have hh := congrArg (fun n => n / scale k) heq
    simpa only [crossValue, sum_div_scale b p hupper] using hh
  have hij : z.1.1 = w.1.1 ∧ z.1.2 = w.1.2 := by
    rcases haddr _ _ _ _ hab with h | h
    · exact h
    · rw [h.1, h.2] at hzlt
      exact False.elim (lt_asymm hzlt hwlt)
  have hlocal : z.2.1.val * p z.1.1 + z.2.2.val * p z.1.2 =
      w.2.1.val * p z.1.1 + w.2.2.val * p z.1.2 := by
    unfold crossValue point at heq
    rw [← hij.1, ← hij.2] at heq
    omega
  have hcoords := coprime_short_sum_injective hk (hlower z.1.1) (hlower z.1.2)
    (hcop _ _ (ne_of_lt hzlt)) z.2.1.isLt z.2.2.isLt w.2.1.isLt w.2.2.isLt hlocal
  exact Prod.ext (Prod.ext hij.1 hij.2)
    (Prod.ext (Fin.ext hcoords.1) (Fin.ext hcoords.2))

/-- The finite set of cross-block sums. -/
def crossSums {t : ℕ} (k : ℕ) (b p : Fin t → ℕ) : Finset ℕ :=
  (crossIndices t k).image (crossValue b p)

/-- Exact cross-sum count: one distinct sum for every local pair in every
unordered pair of distinct blocks. -/
theorem crossSums_card {t k : ℕ} (b p : Fin t → ℕ)
    (hk : 0 < k) (haddr : SidonAddresses b)
    (hlower : ∀ i, k ≤ p i) (hupper : ∀ i, p i ≤ 2 * k)
    (hcop : ∀ i h, i ≠ h → Nat.Coprime (p i) (p h)) :
    (crossSums k b p).card = t.choose 2 * k ^ 2 := by
  rw [crossSums, Finset.card_image_of_injOn
    (crossValue_injOn b p hk haddr hlower hupper hcop)]
  simp [crossIndices, Finset.card_product_filter_lt, pow_two]

/-- The actual union of the arithmetic progression blocks. -/
def blockSet {t : ℕ} (k : ℕ) (b p : Fin t → ℕ) : Finset ℕ :=
  Finset.univ.image (fun z : Fin t × Fin k => point b p z.1 z.2)

/-- The constructed points have distinct block/local coordinates. -/
theorem point_injective {t k : ℕ} (b p : Fin t → ℕ)
    (hk : 0 < k) (haddr : SidonAddresses b)
    (hlower : ∀ i, k ≤ p i) (hupper : ∀ i, p i ≤ 2 * k) :
    Function.Injective (fun z : Fin t × Fin k => point b p z.1 z.2) := by
  intro z w heq
  have hab : b z.1 + b z.1 = b w.1 + b w.1 := by
    have hh := congrArg (fun n => (n + n) / scale k) heq
    simpa only [sum_div_scale b p hupper] using hh
  have hi : z.1 = w.1 := by
    rcases haddr _ _ _ _ hab with h | h <;> exact h.1
  have hp : 0 < p z.1 := lt_of_lt_of_le hk (hlower z.1)
  have hj : z.2.val = w.2.val := by
    dsimp only [point] at heq
    rw [← hi] at heq
    nlinarith
  exact Prod.ext hi (Fin.ext hj)

/-- Exact cardinality of the explicit block construction. -/
theorem blockSet_card {t k : ℕ} (b p : Fin t → ℕ)
    (hk : 0 < k) (haddr : SidonAddresses b)
    (hlower : ∀ i, k ≤ p i) (hupper : ∀ i, p i ≤ 2 * k) :
    (blockSet k b p).card = t * k := by
  rw [blockSet, Finset.card_image_of_injective _
    (point_injective b p hk haddr hlower hupper)]
  simp

/-- A sumset defined explicitly as the image of the Cartesian square. -/
def sumset (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image (fun z => z.1 + z.2)

/-- Every certified cross-block sum belongs to the actual sumset. -/
theorem crossSums_subset_sumset {t k : ℕ} (b p : Fin t → ℕ) :
    crossSums k b p ⊆ sumset (blockSet k b p) := by
  intro n hn
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hn
  apply Finset.mem_image.mpr
  refine ⟨(point b p z.1.1 z.2.1, point b p z.1.2 z.2.2), ?_, rfl⟩
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨(z.1.1, z.2.1), Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨(z.1.2, z.2.2), Finset.mem_univ _, rfl⟩

/-- The counted, unconditional finite cross-block mechanism, expressed on the
actual constructed set rather than on an assumed injectivity conclusion. -/
theorem blockSet_sumset_lower_bound {t k : ℕ} (b p : Fin t → ℕ)
    (hk : 0 < k) (haddr : SidonAddresses b)
    (hlower : ∀ i, k ≤ p i) (hupper : ∀ i, p i ≤ 2 * k)
    (hcop : ∀ i h, i ≠ h → Nat.Coprime (p i) (p h)) :
    (blockSet k b p).card = t * k ∧
    t.choose 2 * k ^ 2 ≤ (sumset (blockSet k b p)).card := by
  refine ⟨blockSet_card b p hk haddr hlower hupper, ?_⟩
  rw [← crossSums_card b p hk haddr hlower hupper hcop]
  exact Finset.card_le_card (crossSums_subset_sumset b p)

/-- Small explicit certificates, independent of any prime-existence theorem. -/
def demoAddresses (i : Fin 4) : ℕ :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 4 else 10

def demoSteps (i : Fin 4) : ℕ :=
  if i.val = 0 then 13 else if i.val = 1 then 17 else if i.val = 2 then 19 else 23

theorem demo_addresses_sidon : SidonAddresses demoAddresses := by
  unfold SidonAddresses
  decide

theorem demo_steps_lower : ∀ i, 12 ≤ demoSteps i := by decide

theorem demo_steps_upper : ∀ i, demoSteps i ≤ 2 * 12 := by decide

theorem demo_steps_coprime :
    ∀ i h, i ≠ h → Nat.Coprime (demoSteps i) (demoSteps h) := by decide

/-- A genuine 48-point finite construction with at least 864 distinct sums. -/
theorem demo_blockSet_sumset :
    (blockSet 12 demoAddresses demoSteps).card = 48 ∧
    864 ≤ (sumset (blockSet 12 demoAddresses demoSteps)).card := by
  exact blockSet_sumset_lower_bound demoAddresses demoSteps (by decide)
    demo_addresses_sidon demo_steps_lower demo_steps_upper demo_steps_coprime

#print axioms coprime_short_sum_injective
#print axioms local_sum_lt_scale
#print axioms sum_div_scale
#print axioms crossValue_injOn
#print axioms crossSums_card
#print axioms point_injective
#print axioms blockSet_card
#print axioms crossSums_subset_sumset
#print axioms blockSet_sumset_lower_bound
#print axioms demo_blockSet_sumset

end NovelVariants.QuasiSidon
