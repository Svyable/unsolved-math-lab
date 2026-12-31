import QuasiSidonSteps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Explicit compact addresses and a finite quasi-Sidon family

For every prime p at least three, quadratic residues encode p Sidon addresses in
an interval of length 2 p^2. Together with the elementary factorial steps, this
gives an explicit finite set A with almost the maximum possible number of sums
and with no Sidon core of relative size 1/p. Every point is at most 13 |A|^2.

This is a finite structural result. It does not improve the extremal constants
in Erdős problem 840, and no literature novelty is asserted.
-/
namespace NovelVariants.QuasiSidon

/-- A carry-separated encoding of the parabola over the prime field. -/
def parabolaAddresses {p : ℕ} (i : Fin p) : ℕ :=
  2 * p * i.val + i.val ^ 2 % p

theorem parabola_address_sum_div {p : ℕ} (hp : 0 < p) (i j : Fin p) :
    (parabolaAddresses i + parabolaAddresses j) / (2 * p) = i.val + j.val := by
  have hi := Nat.mod_lt (i.val ^ 2) hp
  have hj := Nat.mod_lt (j.val ^ 2) hp
  have hr : i.val ^ 2 % p + j.val ^ 2 % p < 2 * p := by omega
  have hscale : 0 < 2 * p := by omega
  have heq : parabolaAddresses i + parabolaAddresses j =
      (i.val ^ 2 % p + j.val ^ 2 % p) + (i.val + j.val) * (2 * p) := by
    unfold parabolaAddresses
    ring
  rw [heq, Nat.add_mul_div_right _ _ hscale, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- The sum and square-sum determine an unordered pair over an odd prime field. -/
theorem parabolaAddresses_sidon {p : ℕ} (hp : Nat.Prime p) (ht : 3 ≤ p) :
    SidonAddresses (parabolaAddresses (p := p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro i j u v heq
  have hsumNat : i.val + j.val = u.val + v.val := by
    have hh := congrArg (fun n => n / (2 * p)) heq
    simpa only [parabola_address_sum_div hp.pos] using hh
  let x : ZMod p := i.val
  let y : ZMod p := j.val
  let z : ZMod p := u.val
  let w : ZMod p := v.val
  have hsum : x + y = z + w := by
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) hsumNat
    simpa only [Nat.cast_add] using hh
  have hsq : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) heq
    simpa [parabolaAddresses, ZMod.natCast_mod, x, y, z, w] using hh
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have hlt : 2 < p := by omega
    change ((2 : ℕ) : ZMod p).val = (0 : ZMod p).val at hv
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  have h2prod : (2 : ZMod p) * (x * y) = 2 * (z * w) := by
    calc
      (2 : ZMod p) * (x * y) = (x + y) ^ 2 - (x ^ 2 + y ^ 2) := by ring
      _ = (z + w) ^ 2 - (z ^ 2 + w ^ 2) := by rw [hsum, hsq]
      _ = 2 * (z * w) := by ring
  have hprod : x * y = z * w := mul_left_cancel₀ htwo h2prod
  have hfactor : (x - z) * (x - w) = 0 := by
    calc
      (x - z) * (x - w) = x ^ 2 - x * (z + w) + z * w := by ring
      _ = x ^ 2 - x * (x + y) + x * y := by rw [← hsum, ← hprod]
      _ = 0 := by ring
  have cast_inj (a b : Fin p) (h : (a.val : ZMod p) = (b.val : ZMod p)) : a = b := by
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using hv
  rcases mul_eq_zero.mp hfactor with h | h
  · have hxz : x = z := sub_eq_zero.mp h
    have hyw : y = w := by
      rw [hxz] at hsum
      exact add_left_cancel hsum
    exact Or.inl ⟨cast_inj i u hxz, cast_inj j v hyw⟩
  · have hxw : x = w := sub_eq_zero.mp h
    have hyz : y = z := by
      rw [hxw] at hsum
      exact add_left_cancel (hsum.trans (add_comm z w))
    exact Or.inr ⟨cast_inj i v hxw, cast_inj j u hyz⟩

theorem parabolaAddresses_lt {p : ℕ} (hp : 0 < p) (i : Fin p) :
    parabolaAddresses i < 2 * p ^ 2 := by
  have hi : i.val + 1 ≤ p := i.isLt
  have himul := Nat.mul_le_mul_left (2 * p) hi
  have hres := Nat.mod_lt (i.val ^ 2) hp
  unfold parabolaAddresses
  nlinarith

/-- The completely explicit prime-indexed finite family. -/
def primeBlockSet (p : ℕ) : Finset ℕ :=
  blockSet (t := p) (factorialLength p) parabolaAddresses factorialSteps

theorem primeBlockSet_card {p : ℕ} (hp : Nat.Prime p) (ht : 3 ≤ p) :
    (primeBlockSet p).card = p * factorialLength p :=
  (factorial_blockSet_count parabolaAddresses (parabolaAddresses_sidon hp ht)).1

/-- A uniform quadratic ambient interval bound. -/
theorem primeBlockSet_bounds {p : ℕ} (hp : Nat.Prime p) (ht : 3 ≤ p)
    {n : ℕ} (hn : n ∈ primeBlockSet p) :
    1 ≤ n ∧ n ≤ 13 * (primeBlockSet p).card ^ 2 := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hn
  let k := factorialLength p
  have hk : 0 < k := factorialLength_pos p
  have hb := (parabolaAddresses_lt hp.pos z.1).le
  have hbase := Nat.mul_le_mul_left (scale k) hb
  have hlocal : z.2.val * factorialSteps z.1 ≤ k * (2 * k) :=
    Nat.mul_le_mul (Nat.le_of_lt z.2.isLt) (factorialSteps_upper z.1)
  have hp2 : 1 ≤ p ^ 2 := by nlinarith [hp.pos]
  have hk2 : 1 ≤ k ^ 2 := by nlinarith [hk]
  have h1 : p ^ 2 ≤ p ^ 2 * k ^ 2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p ^ 2) hk2
  have h2 : k ^ 2 ≤ p ^ 2 * k ^ 2 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (k ^ 2) hp2
  have h3 : 1 ≤ p ^ 2 * k ^ 2 := hp2.trans h1
  constructor
  · unfold point
    omega
  · rw [primeBlockSet_card hp ht]
    change point parabolaAddresses factorialSteps z.1 z.2 ≤ 13 * (p * k) ^ 2
    dsimp only [point, scale] at hbase ⊢
    nlinarith only [hbase, hlocal, h1, h2, h3]

/-- The sumset misses at most a 1/p fraction of the quadratic target,
up to the usual diagonal correction in the universal upper bound. -/
theorem primeBlockSet_sumset_lower {p : ℕ} (hp : Nat.Prime p) (ht : 3 ≤ p) :
    (p - 1) * (primeBlockSet p).card ^ 2 ≤
      2 * p * (sumset (primeBlockSet p)).card := by
  have hc := (factorial_blockSet_count parabolaAddresses
    (parabolaAddresses_sidon hp ht)).2
  have hm := Nat.mul_le_mul_left (2 * p) hc
  have hchoose : p.choose 2 * 2 = p * (p - 1) := by
    simpa using Nat.choose_succ_right_eq p 1
  have heq : 2 * p * (p.choose 2 * factorialLength p ^ 2) =
      (p - 1) * (p * factorialLength p) ^ 2 := by
    calc
      _ = p * (p.choose 2 * 2) * factorialLength p ^ 2 := by ring
      _ = p * (p * (p - 1)) * factorialLength p ^ 2 := by rw [hchoose]
      _ = (p - 1) * (p * factorialLength p) ^ 2 := by ring
  rw [heq, ← primeBlockSet_card hp ht] at hm
  exact hm

/-- Explicit finite compact quasi-Sidon/no-large-core mechanism for every odd
prime at least three. All mathematical input hypotheses are discharged. -/
theorem compact_prime_block_mechanism {p : ℕ} (hp : Nat.Prime p) (ht : 3 ≤ p) :
    (primeBlockSet p).card = p * factorialLength p ∧
    (p - 1) * (primeBlockSet p).card ^ 2 ≤
      2 * p * (sumset (primeBlockSet p)).card ∧
    (∀ n ∈ primeBlockSet p, 1 ≤ n ∧ n ≤ 13 * (primeBlockSet p).card ^ 2) ∧
    ∀ S : Finset ℕ, S ⊆ primeBlockSet p → SidonOn S →
      p * S.card < (primeBlockSet p).card := by
  refine ⟨primeBlockSet_card hp ht, primeBlockSet_sumset_lower hp ht, ?_, ?_⟩
  · intro n hn
    exact primeBlockSet_bounds hp ht hn
  · exact factorial_core_strict_ratio parabolaAddresses ht
      (parabolaAddresses_sidon hp ht)

#print axioms parabolaAddresses_sidon
#print axioms parabolaAddresses_lt
#print axioms primeBlockSet_card
#print axioms primeBlockSet_bounds
#print axioms primeBlockSet_sumset_lower
#print axioms compact_prime_block_mechanism

/-- The universal upper bound, including the diagonal sums. -/
theorem sumset_card_upper_bound (A : Finset ℕ) :
    (sumset A).card ≤ A.card.choose 2 + A.card := by
  let C := ((A ×ˢ A).filter (fun z : ℕ × ℕ => z.1 < z.2)).image
    (fun z => z.1 + z.2)
  let D := A.image (fun x => x + x)
  have hsub : sumset A ⊆ C ∪ D := by
    intro n hn
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    rcases lt_trichotomy x y with h | h | h
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩, rfl⟩)
    · subst y
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_image.mpr
        ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, h⟩,
          Nat.add_comm y x⟩)
  have hC : C.card ≤ A.card.choose 2 := by
    calc
      C.card ≤ ((A ×ˢ A).filter (fun z : ℕ × ℕ => z.1 < z.2)).card :=
        Finset.card_image_le
      _ = A.card.choose 2 := Finset.card_product_filter_lt
  have hD : D.card ≤ A.card := Finset.card_image_le
  calc
    (sumset A).card ≤ (C ∪ D).card := Finset.card_le_card hsub
    _ ≤ C.card + D.card := Finset.card_union_le _ _
    _ ≤ A.card.choose 2 + A.card := Nat.add_le_add hC hD

theorem primeBlockSet_sumset_upper (p : ℕ) :
    (sumset (primeBlockSet p)).card ≤
      (primeBlockSet p).card.choose 2 + (primeBlockSet p).card :=
  sumset_card_upper_bound (primeBlockSet p)

#print axioms sumset_card_upper_bound
#print axioms primeBlockSet_sumset_upper

end NovelVariants.QuasiSidon
