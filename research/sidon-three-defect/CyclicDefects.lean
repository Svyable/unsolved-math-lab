import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ext
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Defs

/-!
# Cyclic difference defects of Sidon sets — the finite core

Lean certification of the three finite identities of
`CYCLIC-DEFECTS.md` (Svyable/unsolved-math-lab PR #38,
branch `research/cyclic-difference-defects`, commit `4a30d4f`),
"Endpoint concentration forces macroscopic cyclic difference defects".

Certified here (finite core only):

1. **Counting identity / defect balance** (`defect_balance`): for Sidon `B`
   with `|B| = m`, `Z_B - P_B = (v-1)/2 - C(m,2)`, where `Z_B` counts missing
   cyclic difference classes and `P_B` duplicated ones; at the matched
   modulus `v = m(m-1)+1` this gives `Z_B = P_B` (`defect_balance_matched`).
   The non-Sidon inequality `Z_B - P_B ≥ (v-1)/2 - C(m,2)` is also proved
   (`defect_balance_le`).
2. **Generalized window variance** (`window_variance` and
   `window_variance_matched`): the exact variance identity, general form
   with the correction term `H²[1-(m²-m+1)/v]` and the matched-modulus form.
3. **Translation average** (`translation_average`): for a perfect cyclic
   difference set `D`, `(1/v)∑_t L_t(h) = h(h+1)/(2v)`.

Still written-only (not certified here): the asymptotic wrapper of §5
(variance-doubling `→ P_B, Z_B ≥ (1/2-o(1))m` under endpoint
concentration). The split is stated exactly in `CYCLIC-DEFECTS.md` §6.

## Load-bearing conventions (replay-forced, see CYCLIC-DEFECTS.md §1)

* `B - B` means the set `posDiffs B` of **positive integer differences**
  `{b - a : b > a in B}`, read in `[0, v-1]`. Under the modular reading
  `r_B(d) ∈ {0, 2}` always, "Perfect (`r = 1`)" never occurs, and the
  counting identity FAILS (e.g. `D = {0,1,3}`, `v = 7` gives `Z - P = -3`
  against RHS `0`). The integer reading is used throughout.
* The variance identity needs the matched-modulus hypothesis (or the
  general form with the correction term): the short form is exact iff
  `v = m(m-1)+1`.

Toolchain: Lean `v4.35.0-rc2`, Mathlib `0653561` (as in this repo's
`formalization/palomar/*` subprojects). Checked with a single-file
`lake env lean` against the prebuilt Mathlib oleans; no project build
is required for this file. The imports are a trimmed set (tactics +
Finset/BigOperators/Nat-cast/Rat-cast only, no `Mathlib.Tactic` umbrella):
the full umbrella cannot be loaded inside one VM uptime window on this
machine (cold-cache import load ~2h, VM restarts every ~2h), while the
trimmed set loads in well under an hour. `omega`, `obtain`, `rcases`,
`push_cast`, `exact_mod_cast` are Lean-core tactics in v4.35.0-rc2 and
need no import; `ring`, `linarith`, `field_simp`, `norm_num`, `split_ifs`,
`ext` are imported explicitly above.
-/

open Finset BigOperators

namespace CyclicDefects

/-! ### §1. Definitions -/

/-- Positive integer differences of `B`, read in `[0, v-1]`:
`{b - a : a < b in B}`. This integer reading is load-bearing (§1). -/
def posDiffs (B : Finset ℕ) : Finset ℕ :=
  ((B ×ˢ B).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)

/-- `B` is Sidon: distinct unordered pairs have distinct positive differences. -/
def Sidon (B : Finset ℕ) : Prop :=
  ∀ a b c d : ℕ, a ∈ B → b ∈ B → c ∈ B → d ∈ B → a < b → c < d →
    b - a = d - c → a = c ∧ b = d

/-- The cyclic class count `r_B(d) = 1_{d ∈ B-B} + 1_{v-d ∈ B-B}` for
`1 ≤ d ≤ (v-1)/2`. Each class is Missing (`r = 0`), Perfect (`r = 1`),
or Duplicated (`r = 2`). -/
def rB (B : Finset ℕ) (v d : ℕ) : ℕ :=
  (if d ∈ posDiffs B then 1 else 0) + (if v - d ∈ posDiffs B then 1 else 0)

/-- Number of missing cyclic classes `Z_B`. -/
def missCount (B : Finset ℕ) (v : ℕ) : ℕ :=
  ((Finset.Icc 1 ((v - 1) / 2)).filter (fun d => rB B v d = 0)).card

/-- Number of duplicated cyclic classes `P_B`. -/
def dupCount (B : Finset ℕ) (v : ℕ) : ℕ :=
  ((Finset.Icc 1 ((v - 1) / 2)).filter (fun d => rB B v d = 2)).card

/-! ### §2. Counting identity (defect balance) -/

/-- The number of ordered pairs `(a, b) ∈ B × B` with `a < b` is `C(m, 2)`. -/
lemma card_pairs_lt (B : Finset ℕ) :
    ((B ×ˢ B).filter (fun p => p.1 < p.2)).card = B.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 B]
  apply Finset.card_bij (fun p _ => {p.1, p.2})
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp ⊢
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    exact ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
      by simp [Finset.card_pair (by omega : p.1 ≠ p.2)]⟩
  · intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_product] at hp hq
    obtain ⟨⟨_, _⟩, hab⟩ := hp
    obtain ⟨⟨_, _⟩, hcd⟩ := hq
    have h' : ({p.1, p.2} : Set ℕ) = {q.1, q.2} := by
      have hc := congrArg (fun s : Finset ℕ => (s : Set ℕ)) h
      simpa only [Finset.coe_insert, Finset.coe_singleton] using hc
    rcases Set.pair_eq_pair_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    obtain ⟨hsub, hcard⟩ := hS
    rw [Finset.card_eq_two] at hcard
    obtain ⟨a, b, hab, rfl⟩ := hcard
    have ha : a ∈ B := hsub (by simp)
    have hb : b ∈ B := hsub (by simp)
    refine ⟨(min a b, max a b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases le_total a b with h | h
        · simp [min_eq_left h, ha]
        · simp [min_eq_right h, hb]
      · rcases le_total a b with h | h
        · simp [max_eq_right h, hb]
        · simp [max_eq_left h, ha]
      · exact min_lt_max.mpr hab
    · rcases lt_or_gt_of_ne hab with h | h
      · simp [min_eq_left h.le, max_eq_right h.le]
      · simp [min_eq_right h.le, max_eq_left h.le, Finset.pair_comm]

/-- For Sidon `B`, the number of distinct positive differences is `C(m, 2)`. -/
lemma card_posDiffs {B : Finset ℕ} (hS : Sidon B) :
    (posDiffs B).card = B.card.choose 2 := by
  unfold posDiffs
  rw [Finset.card_image_of_injOn]
  · exact card_pairs_lt B
  · intro p hp q hq h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp hq
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    obtain ⟨⟨hc, hd⟩, hcd⟩ := hq
    exact Prod.ext_iff.mpr (hS p.1 p.2 q.1 q.2 ha hb hc hd hab hcd h)

/-- Positive differences of `B ⊆ [0, v-1]` lie in `[1, v-1]`. -/
lemma posDiffs_subset {B : Finset ℕ} {v : ℕ} (hB : B ⊆ Finset.range v) :
    posDiffs B ⊆ Finset.Icc 1 (v - 1) := by
  intro d hd
  simp only [posDiffs, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hd
  obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩ := hd
  have ha' : a < v := Finset.mem_range.mp (hB ha)
  have hb' : b < v := Finset.mem_range.mp (hB hb)
  simp only [Finset.mem_Icc]
  omega

/-- `r_B(d) ≤ 2` for every `d`. -/
lemma rB_le_two (B : Finset ℕ) (v d : ℕ) : rB B v d ≤ 2 := by
  unfold rB
  split_ifs <;> omega

/-- Summing `r_B` over the cyclic classes counts the distinct positive
differences: the first indicator counts differences in `[1, (v-1)/2]`,
the second those in `[(v+1)/2, v-1]` via `d ↦ v - d`. -/
lemma sum_rB {B : Finset ℕ} {v : ℕ} (hB : B ⊆ Finset.range v) (hv : Odd v) :
    ∑ d ∈ Finset.Icc 1 ((v - 1) / 2), rB B v d = (posDiffs B).card := by
  have hDsub : posDiffs B ⊆ Finset.Icc 1 (v - 1) := posDiffs_subset hB
  have hlow : (Finset.Icc 1 ((v - 1) / 2)).filter (· ∈ posDiffs B)
      = (posDiffs B).filter (· ≤ (v - 1) / 2) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, hd⟩; exact ⟨hd, h2⟩
    · rintro ⟨hd, h2⟩
      have hd' := hDsub hd
      simp only [Finset.mem_Icc] at hd'
      exact ⟨⟨by omega, h2⟩, hd⟩
  have himg : (Finset.Icc 1 ((v - 1) / 2)).image (fun d => v - d)
      = Finset.Icc ((v + 1) / 2) (v - 1) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩; omega
    · intro ⟨h1, h2⟩
      refine ⟨v - e, ?_, ?_⟩
      · rcases hv with ⟨k, rfl⟩
        omega
      · omega
  have hhigh : ∑ d ∈ Finset.Icc 1 ((v - 1) / 2),
        (if v - d ∈ posDiffs B then (1 : ℕ) else 0)
      = ((posDiffs B).filter (fun d => (v + 1) / 2 ≤ d)).card := by
    have hinj : ∀ x ∈ Finset.Icc 1 ((v - 1) / 2),
        ∀ y ∈ Finset.Icc 1 ((v - 1) / 2), v - x = v - y → x = y := by
      intro x hx y hy h
      simp only [Finset.mem_Icc] at hx hy
      omega
    have hsumimg : (∑ d ∈ Finset.Icc 1 ((v - 1) / 2),
          (if v - d ∈ posDiffs B then (1 : ℕ) else 0))
        = ∑ y ∈ (Finset.Icc 1 ((v - 1) / 2)).image (fun d => v - d),
          (if y ∈ posDiffs B then (1 : ℕ) else 0) :=
      (Finset.sum_image (g := fun d => v - d)
        (f := fun y => if y ∈ posDiffs B then (1 : ℕ) else 0) hinj).symm
    rw [hsumimg, himg, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hd⟩
      have hd' := hDsub hd
      simp only [Finset.mem_Icc] at hd'
      exact ⟨hd, h1⟩
    · rintro ⟨hd, h2⟩
      have hd' := hDsub hd
      simp only [Finset.mem_Icc] at hd'
      exact ⟨⟨by omega, by omega⟩, hd⟩
  have hsplit : ((posDiffs B).filter (· ≤ (v - 1) / 2)).card
      + ((posDiffs B).filter (fun d => (v + 1) / 2 ≤ d)).card
      = (posDiffs B).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := posDiffs B) (p := fun d => d ≤ (v - 1) / 2)
    have hneg : (posDiffs B).filter (fun d => ¬ d ≤ (v - 1) / 2)
        = (posDiffs B).filter (fun d => (v + 1) / 2 ≤ d) := by
      have hvpos : 0 < v := by rcases hv with ⟨k, hk⟩; omega
      ext d
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hd, h2⟩; exact ⟨hd, by omega⟩
      · rintro ⟨hd, h2⟩; exact ⟨hd, by omega⟩
    rw [hneg] at h
    exact h
  calc ∑ d ∈ Finset.Icc 1 ((v - 1) / 2), rB B v d
      = ∑ d ∈ Finset.Icc 1 ((v - 1) / 2), (if d ∈ posDiffs B then (1 : ℕ) else 0)
        + ∑ d ∈ Finset.Icc 1 ((v - 1) / 2), (if v - d ∈ posDiffs B then (1 : ℕ) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro d _
          rfl
    _ = ((posDiffs B).filter (· ≤ (v - 1) / 2)).card
        + ((posDiffs B).filter (fun d => (v + 1) / 2 ≤ d)).card := by
          rw [Finset.sum_boole, Nat.cast_id, hlow, hhigh]
    _ = (posDiffs B).card := hsplit

/-- The sum of `r_B` splits as `(#classes) + P_B - Z_B`: each duplicated
class contributes one extra over the perfect count, each missing class one less. -/
lemma sum_rB_split {B : Finset ℕ} {v : ℕ} :
    ∑ d ∈ Finset.Icc 1 ((v - 1) / 2), rB B v d
      = (Finset.Icc 1 ((v - 1) / 2)).card + dupCount B v - missCount B v := by
  have hpt : ∀ d ∈ Finset.Icc 1 ((v - 1) / 2),
      rB B v d = 1 + (if rB B v d = 2 then 1 else 0) - (if rB B v d = 0 then 1 else 0) := by
    intro d _
    have hle := rB_le_two B v d
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hpt]
  have hsub : ∀ d ∈ Finset.Icc 1 ((v - 1) / 2),
      (if rB B v d = 0 then (1 : ℕ) else 0)
        ≤ 1 + (if rB B v d = 2 then (1 : ℕ) else 0) := by
    intro d _
    split_ifs <;> omega
  rw [Finset.sum_tsub_distrib _ hsub, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_boole, Finset.sum_boole]
  simp [dupCount, missCount]

/-- **Defect balance (§2).** For Sidon `B`, `Z_B - P_B = (v-1)/2 - C(m,2)`. -/
theorem defect_balance {B : Finset ℕ} {v : ℕ} (hS : Sidon B)
    (hB : B ⊆ Finset.range v) (hv : Odd v) :
    (missCount B v : ℤ) - (dupCount B v : ℤ)
      = (((v - 1) / 2 : ℕ) : ℤ) - (B.card.choose 2 : ℤ) := by
  have hsum : ∑ d ∈ Finset.Icc 1 ((v - 1) / 2), rB B v d = B.card.choose 2 := by
    rw [sum_rB hB hv, card_posDiffs hS]
  have hsplit := sum_rB_split (B := B) (v := v)
  rw [hsum] at hsplit
  have hcard : (Finset.Icc 1 ((v - 1) / 2)).card = (v - 1) / 2 := by
    rw [Nat.card_Icc]; omega
  have hZle : missCount B v ≤ (Finset.Icc 1 ((v - 1) / 2)).card :=
    Finset.card_filter_le _ _
  rw [hcard] at hsplit hZle
  omega

/-- **Corollary (§2).** At the matched modulus `v = m(m-1)+1`,
`(v-1)/2 = C(m,2)`, so `Z_B = P_B`: every duplicated class is paid for
by a missing class. -/
theorem defect_balance_matched {B : Finset ℕ} {v : ℕ} (hS : Sidon B)
    (hB : B ⊆ Finset.range v) (hv : Odd v) (hm : v = B.card * (B.card - 1) + 1) :
    missCount B v = dupCount B v := by
  have h := defect_balance hS hB hv
  have hchoose : B.card.choose 2 = B.card * (B.card - 1) / 2 := Nat.choose_two_right _
  have hv2 : (v - 1) / 2 = B.card * (B.card - 1) / 2 := by omega
  rw [hchoose, hv2] at h
  have : (missCount B v : ℤ) = (dupCount B v : ℤ) := by linarith
  exact_mod_cast this

/-- **Remark (§2).** For non-Sidon `B` the identity becomes the inequality
`Z_B - P_B ≥ (v-1)/2 - C(m,2)`, since distinct positive differences then
number `< C(m,2)`. -/
theorem defect_balance_le {B : Finset ℕ} {v : ℕ}
    (hB : B ⊆ Finset.range v) (hv : Odd v) :
    (((v - 1) / 2 : ℕ) : ℤ) - (B.card.choose 2 : ℤ)
      ≤ (missCount B v : ℤ) - (dupCount B v : ℤ) := by
  have hsum := sum_rB hB hv
  have hcard : (posDiffs B).card ≤ B.card.choose 2 := by
    unfold posDiffs
    rw [← card_pairs_lt B]
    exact Finset.card_image_le
  have hsplit := sum_rB_split (B := B) (v := v)
  have hcardIcc : (Finset.Icc 1 ((v - 1) / 2)).card = (v - 1) / 2 := by
    rw [Nat.card_Icc]; omega
  have hZle : missCount B v ≤ (Finset.Icc 1 ((v - 1) / 2)).card :=
    Finset.card_filter_le _ _
  rw [hcardIcc] at hsplit hZle
  have hsplit2 : (posDiffs B).card
      = (v - 1) / 2 + dupCount B v - missCount B v := by
    rw [← hsum]; exact hsplit
  omega

/-! ### §3. Generalized window variance -/

/-- Cyclic window count: points of `B` in the length-`H` cyclic window
starting at `c`. `b` is in the window iff the forward cyclic distance
from `c` to `b`, `(b + v - c) % v`, is `< H`. -/
def winCount (B : Finset ℕ) (v H c : ℕ) : ℕ :=
  (B.filter (fun b => (b + v - c) % v < H)).card

/-- Inversion for the cyclic shift: `(b + v - ((b + v - c) % v)) % v = c`. -/
lemma mod_inv {b c v : ℕ} (hb : b < v) (hc : c < v) (hv : 0 < v) :
    (b + v - ((b + v - c) % v)) % v = c := by
  rcases lt_or_ge b c with h | h
  · have h1 : (b + v - c) % v = b + v - c := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : b + v - (b + v - c) = c := by omega
    rw [h2, Nat.mod_eq_of_lt hc]
  · have h1 : (b + v - c) % v = b - c := by
      have he : b + v - c = v + (b - c) := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : b + v - (b - c) = v + c := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hc]

/-- Each point lies in exactly `H` windows: `c ↦ (b + v - c) % v` is a
bijection of `[0, v)` onto itself. -/
lemma count_window {b v H : ℕ} (hv : 0 < v) (hb : b < v) (hH : H ≤ v) :
    ((Finset.range v).filter (fun c => (b + v - c) % v < H)).card = H := by
  have hbij : ((Finset.range v).filter (fun c => (b + v - c) % v < H)).card
      = (Finset.range H).card := by
    apply Finset.card_bij (fun c _ => (b + v - c) % v)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
      exact hc.2
    · intro c1 hc1 c2 hc2 h
      simp only [Finset.mem_filter, Finset.mem_range] at hc1 hc2
      have e1 := mod_inv hb hc1.1 hv
      have e2 := mod_inv hb hc2.1 hv
      rw [h] at e1
      exact e1.symm.trans e2
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hr' : r < v := by omega
      refine ⟨(b + v - r) % v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hv, ?_⟩
        rw [mod_inv hb hr' hv]
        exact hr
      · exact mod_inv hb hr' hv
  rw [hbij, Finset.card_range]

/-- The number of `r ∈ [0, v)` with `r < H` and `(r + δ) % v < H`,
for `1 ≤ δ ≤ v - 1` and `H ≤ (v+1)/2`: the two branches
(`r < v - δ` and `r ≥ v - δ`) contribute `(H - δ)` and `(H - (v - δ))`. -/
lemma count_r {δ v H : ℕ} (hv : 0 < v) (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ v - 1)
    (hH : H ≤ (v + 1) / 2) :
    ((Finset.range v).filter (fun r => r < H ∧ (r + δ) % v < H)).card
      = (H - δ) + (H - (v - δ)) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range v).filter (fun r => r < H ∧ (r + δ) % v < H))
    (p := fun r => r < v - δ)
  have hA : ((Finset.range v).filter (fun r => r < H ∧ (r + δ) % v < H)).filter
        (fun r => r < v - δ) = Finset.range (H - δ) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hrH, hmod⟩, hrδ⟩
      have hmod' : (r + δ) % v = r + δ := Nat.mod_eq_of_lt (by omega)
      omega
    · intro hr
      have hmod' : (r + δ) % v = r + δ := Nat.mod_eq_of_lt (by omega)
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  have hB : ((Finset.range v).filter (fun r => r < H ∧ (r + δ) % v < H)).filter
        (fun r => ¬ r < v - δ) = Finset.Ico (v - δ) (min H (v + H - δ)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hrv, hrH, hmod⟩, hrδ⟩
      have hmod' : (r + δ) % v = r + δ - v := by
        have he : r + δ = v + (r + δ - v) := by omega
        conv_lhs => rw [he]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by omega, by omega⟩
    · rintro ⟨hr1, hr2⟩
      have hmod' : (r + δ) % v = r + δ - v := by
        have he : r + δ = v + (r + δ - v) := by omega
        conv_lhs => rw [he]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  rw [hA, hB, Finset.card_range, Nat.card_Ico] at hsplit
  omega

/-- A window contains both `b₁` and `b₂` for exactly `(H - d)⁺` starts,
where `d` is the cyclic distance between them; needs `H ≤ (v+1)/2`
so the two arcs cannot both wrap. -/
lemma count_window_pair {b1 b2 v H : ℕ} (hv : Odd v) (hb1 : b1 < v) (hb2 : b2 < v)
    (hne : b1 ≠ b2) (hH : H ≤ (v + 1) / 2) :
    ((Finset.range v).filter
        (fun c => (b1 + v - c) % v < H ∧ (b2 + v - c) % v < H)).card
      = H - min ((b2 + v - b1) % v) ((b1 + v - b2) % v) := by
  have hvpos : 0 < v := by
    rcases hv with ⟨k, hk⟩; omega
  set δ := (b2 + v - b1) % v with hδdef
  have hδ1 : 1 ≤ δ := by
    rcases le_total b2 b1 with h | h
    · have e : (b2 + v - b1) % v = b2 + v - b1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have e : (b2 + v - b1) % v = b2 - b1 := by
        have he : b2 + v - b1 = v + (b2 - b1) := by omega
        rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  have hδ2 : δ ≤ v - 1 := by
    have hmodlt : (b2 + v - b1) % v < v := Nat.mod_lt _ hvpos
    omega
  have hδsum : (b2 + v - b1) % v + (b1 + v - b2) % v = v := by
    rcases le_total b2 b1 with h | h
    · have e1 : (b2 + v - b1) % v = b2 + v - b1 := Nat.mod_eq_of_lt (by omega)
      have e2 : (b1 + v - b2) % v = b1 - b2 := by
        have he : b1 + v - b2 = v + (b1 - b2) := by omega
        rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (b2 + v - b1) % v = b2 - b1 := by
        have he : b2 + v - b1 = v + (b2 - b1) := by omega
        rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have e2 : (b1 + v - b2) % v = b1 + v - b2 := Nat.mod_eq_of_lt (by omega)
      omega
  have key : ∀ c : ℕ, c < v →
      (b2 + v - c) % v = ((b1 + v - c) % v + δ) % v := by
    intro c hc
    have heq : (b1 + v - c) + (b2 + v - b1) = (b2 + v - c) + v := by omega
    have h2 : ((b1 + v - c) + (b2 + v - b1)) % v
        = ((b1 + v - c) % v + (b2 + v - b1) % v) % v := Nat.add_mod _ _ _
    rw [heq, Nat.add_mod_right] at h2
    exact h2
  have hbij : ((Finset.range v).filter
        (fun c => (b1 + v - c) % v < H ∧ (b2 + v - c) % v < H)).card
      = ((Finset.range v).filter (fun r => r < H ∧ (r + δ) % v < H)).card := by
    apply Finset.card_bij (fun c _ => (b1 + v - c) % v)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
      obtain ⟨hc1, hc2, hc3⟩ := hc
      refine ⟨Nat.mod_lt _ hvpos, hc2, ?_⟩
      rw [← key c hc1]
      exact hc3
    · intro c1 hc1 c2 hc2 h
      simp only [Finset.mem_filter, Finset.mem_range] at hc1 hc2
      have e1 := mod_inv hb1 hc1.1 hvpos
      have e2 := mod_inv hb1 hc2.1 hvpos
      rw [h] at e1
      exact e1.symm.trans e2
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨hr1, hr2, hr3⟩ := hr
      have hr1' : r < v := by omega
      refine ⟨(b1 + v - r) % v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hvpos, ?_, ?_⟩
        · rw [mod_inv hb1 hr1' hvpos]
          exact hr2
        · have hk := key ((b1 + v - r) % v) (Nat.mod_lt _ hvpos)
          rw [mod_inv hb1 hr1' hvpos] at hk
          rw [hk]
          exact hr3
      · exact mod_inv hb1 hr1' hvpos
  rw [hbij, count_r hvpos hδ1 hδ2 hH]
  have hδ' : (b1 + v - b2) % v = v - δ := by omega
  rw [hδ']
  omega

/-- The total window mass is `mH`: each point lies in exactly `H` windows. -/
lemma sum_winCount {B : Finset ℕ} {v H : ℕ} (hB : B ⊆ Finset.range v)
    (hv : 0 < v) (hH : H ≤ v) :
    ∑ c ∈ Finset.range v, winCount B v H c = B.card * H := by
  unfold winCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ b ∈ B,
      (∑ c ∈ Finset.range v, (if (b + v - c) % v < H then (1 : ℕ) else 0)) = H := by
    intro b hb
    rw [Finset.sum_boole]
    exact count_window hv (Finset.mem_range.mp (hB hb)) hH
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- The fiber of `δ ↦ min δ (v - δ)` over `d ∈ [1, (v-1)/2]` has
cardinality `r_B(d)`: it is `{d, v - d} ∩ (B - B)`. -/
lemma card_fiber_min {B : Finset ℕ} {v d : ℕ} (hB : B ⊆ Finset.range v)
    (hv : Odd v) (hd : d ∈ Finset.Icc 1 ((v - 1) / 2)) :
    ((posDiffs B).filter (fun δ => min δ (v - δ) = d)).card = rB B v d := by
  have hDsub : posDiffs B ⊆ Finset.Icc 1 (v - 1) := posDiffs_subset hB
  simp only [Finset.mem_Icc] at hd
  obtain ⟨hd1, hd2⟩ := hd
  have hdne : d ≠ v - d := by omega
  have hfib : (posDiffs B).filter (fun δ => min δ (v - δ) = d)
      = (posDiffs B).filter (fun δ => δ = d) ∪ (posDiffs B).filter (fun δ => δ = v - d) := by
    ext δ
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hδ, hmin⟩
      have hδ' := hDsub hδ
      simp only [Finset.mem_Icc] at hδ'
      have : δ = d ∨ δ = v - d := by omega
      rcases this with h | h
      · exact Or.inl ⟨hδ, h⟩
      · exact Or.inr ⟨hδ, h⟩
    · rintro (⟨hδ, rfl⟩ | ⟨hδ, rfl⟩)
      · exact ⟨hδ, by omega⟩
      · refine ⟨hδ, ?_⟩
        have hδ' := hDsub hδ
        simp only [Finset.mem_Icc] at hδ'
        omega
  rw [hfib]
  have hdisj : Disjoint ((posDiffs B).filter (fun δ => δ = d))
      ((posDiffs B).filter (fun δ => δ = v - d)) := by
    rw [Finset.disjoint_left]
    intro δ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hsingle : ∀ e : ℕ, ((posDiffs B).filter (fun δ => δ = e)).card
      = (if e ∈ posDiffs B then 1 else 0) := by
    intro e
    by_cases he : e ∈ posDiffs B
    · have : (posDiffs B).filter (fun δ => δ = e) = {e} := by
        ext δ
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ he, h⟩⟩
      rw [this, Finset.card_singleton, if_pos he]
    · have : (posDiffs B).filter (fun δ => δ = e) = ∅ := by
        ext δ
        simp only [Finset.mem_filter, Finset.notMem_empty]
        exact ⟨fun ⟨hδ, h⟩ => absurd (h ▸ hδ) he, fun h => h.elim⟩
      rw [this, Finset.card_empty, if_neg he]
  rw [hsingle d, hsingle (v - d)]
  rfl

/-- Grouping the defect sum by cyclic class: `∑_{δ ∈ B-B} (H - min δ (v-δ))`
equals `∑_{d < H} (H - d) * r_B(d)`. -/
lemma sum_defect_group {B : Finset ℕ} {v H : ℕ} (hB : B ⊆ Finset.range v)
    (hv : Odd v) (hH : H ≤ (v + 1) / 2) :
    ∑ δ ∈ posDiffs B, (H - min δ (v - δ))
      = ∑ d ∈ Finset.Icc 1 (H - 1), (H - d) * rB B v d := by
  have hmaps : ∀ δ ∈ posDiffs B, min δ (v - δ) ∈ Finset.Icc 1 ((v - 1) / 2) := by
    intro δ hδ
    have hδ' := posDiffs_subset hB hδ
    simp only [Finset.mem_Icc] at hδ' ⊢
    rcases hv with ⟨k, rfl⟩
    rcases le_total δ (2 * k + 1 - δ) with hle | hle
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hle]; omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (f := fun δ => H - min δ (v - δ))
  rw [← hfib]
  have hsum1 : ∑ d ∈ Finset.Icc 1 ((v - 1) / 2),
        ∑ δ ∈ (posDiffs B).filter (fun δ => min δ (v - δ) = d), (H - min δ (v - δ))
      = ∑ d ∈ Finset.Icc 1 ((v - 1) / 2), (H - d) * rB B v d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hpt : ∀ δ ∈ (posDiffs B).filter (fun δ => min δ (v - δ) = d),
        (H - min δ (v - δ)) = H - d := by
      intro δ hδ
      simp only [Finset.mem_filter] at hδ
      rw [hδ.2]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [card_fiber_min hB hv hd, Nat.mul_comm]
  rw [hsum1]
  symm
  apply Finset.sum_subset
  · intro d hd
    simp only [Finset.mem_Icc] at hd ⊢
    omega
  · intro d hd hnd
    simp only [Finset.mem_Icc] at hd
    by_cases hdH : d ≤ H - 1
    · exact absurd (by simp only [Finset.mem_Icc]; omega : d ∈ Finset.Icc 1 (H - 1)) hnd
    · have h0 : H - d = 0 := by omega
      rw [h0, Nat.zero_mul]

/-- `∑_{d=1}^{H-1} (H - d) = H(H-1)/2` (over ℚ). -/
lemma sum_triangular (H : ℕ) (hH : 1 ≤ H) :
    (∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℚ)) = H * (H - 1) / 2 := by
  have h1 : (∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℚ))
      = ∑ k ∈ Finset.Icc 1 (H - 1), (k : ℚ) := by
    apply Finset.sum_bij (fun d _ => H - d)
    · intro d hd
      simp only [Finset.mem_Icc] at hd ⊢
      omega
    · intro d1 hd1 d2 hd2 h
      simp only [Finset.mem_Icc] at hd1 hd2
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨H - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro d hd
      rfl
  rw [h1]
  have hsucc : H - 1 + 1 = H := by omega
  have h2 : (∑ k ∈ Finset.Icc 1 (H - 1), (k : ℚ))
      = ∑ k ∈ Finset.range H, (k : ℚ) := by
    have hIcc : Finset.Icc 1 (H - 1) = Finset.Ico 1 H := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    conv_rhs => rw [← hsucc]
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [h2]
  have h3 := Finset.sum_range_id_mul_two (n := H)
  have h3' : (∑ k ∈ Finset.range H, (k : ℚ)) * 2 = H * (H - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) h3
    push_cast at h
    rw [Nat.cast_sub (show 1 ≤ H by omega), Nat.cast_one] at h
    exact h
  linarith

/-- Number of cyclic windows of length `H` containing both `b₁` and `b₂`. -/
def winPairCount (v H b1 b2 : ℕ) : ℕ :=
  ((Finset.range v).filter (fun c => (b1 + v - c) % v < H ∧ (b2 + v - c) % v < H)).card

/-- `winPairCount` is symmetric in the two points. -/
lemma winPairCount_symm (v H b1 b2 : ℕ) :
    winPairCount v H b1 b2 = winPairCount v H b2 b1 := by
  unfold winPairCount
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩

/-- A window contains `b` twice iff it contains `b` once. -/
lemma winPairCount_self (v H b : ℕ) :
    winPairCount v H b b = ((Finset.range v).filter (fun c => (b + v - c) % v < H)).card := by
  unfold winPairCount
  congr 1
  ext c
  simp

/-- The sum of squared window counts: `∑_c X_c² = mH + 2∑_{d<H} (H-d) r_B(d)`.
The proof double-counts pairs `(c, b₁, b₂)`: the diagonal contributes `H`
per point, and each unordered pair contributes `2(H-d)⁺` where `d` is its
cyclic class, grouped by `r_B(d)` via `sum_defect_group`. -/
lemma sum_winCount_sq {B : Finset ℕ} {v H : ℕ} (hS : Sidon B) (hB : B ⊆ Finset.range v)
    (hv : Odd v) (hH : 1 ≤ H) (hH2 : H ≤ (v + 1) / 2) :
    ∑ c ∈ Finset.range v, (winCount B v H c) ^ 2
      = B.card * H + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), (H - d) * rB B v d := by
  have hvpos : 0 < v := by rcases hv with ⟨k, hk⟩; omega
  have hexp : ∀ c ∈ Finset.range v, (winCount B v H c) ^ 2
      = ∑ b1 ∈ B, ∑ b2 ∈ B,
        (if (b1 + v - c) % v < H then (1 : ℕ) else 0)
          * (if (b2 + v - c) % v < H then (1 : ℕ) else 0) := by
    intro c _
    unfold winCount
    rw [Finset.card_filter, sq, Finset.sum_mul_sum]
  have hswap : (∑ c ∈ Finset.range v, ∑ b1 ∈ B, ∑ b2 ∈ B,
        (if (b1 + v - c) % v < H then (1 : ℕ) else 0)
          * (if (b2 + v - c) % v < H then (1 : ℕ) else 0))
      = ∑ b1 ∈ B, ∑ b2 ∈ B, ∑ c ∈ Finset.range v,
        (if (b1 + v - c) % v < H then (1 : ℕ) else 0)
          * (if (b2 + v - c) % v < H then (1 : ℕ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b1 _
    exact Finset.sum_comm
  have hpc : ∀ b1 b2 : ℕ,
      (∑ c ∈ Finset.range v, (if (b1 + v - c) % v < H then (1 : ℕ) else 0)
          * (if (b2 + v - c) % v < H then (1 : ℕ) else 0))
        = winPairCount v H b1 b2 := by
    intro b1 b2
    have hpt : ∀ c : ℕ, (if (b1 + v - c) % v < H then (1 : ℕ) else 0)
          * (if (b2 + v - c) % v < H then (1 : ℕ) else 0)
        = if (b1 + v - c) % v < H ∧ (b2 + v - c) % v < H then 1 else 0 := by
      intro c
      by_cases h1 : (b1 + v - c) % v < H <;> by_cases h2 : (b2 + v - c) % v < H <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_boole]
    rfl
  rw [Finset.sum_congr rfl hexp, hswap,
    Finset.sum_congr rfl (fun b1 _ => Finset.sum_congr rfl (fun b2 _ => hpc b1 b2))]
  -- Split the diagonal off.
  have hdiag : ∀ b1 ∈ B, (∑ b2 ∈ B, winPairCount v H b1 b2)
      = H + ∑ b2 ∈ B.erase b1, winPairCount v H b1 b2 := by
    intro b1 hb1
    rw [← Finset.add_sum_erase B _ hb1]
    congr 1
    rw [winPairCount_self,
      count_window hvpos (Finset.mem_range.mp (hB hb1)) (by omega : H ≤ v)]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
  have hdiag2 : (∑ _b1 ∈ B, H) = B.card * H := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [hdiag2]
  congr 1
  -- Group the off-diagonal sum by cyclic class.
  have hsplit : ∀ b1 ∈ B, (∑ b2 ∈ B.erase b1, winPairCount v H b1 b2)
      = (∑ b2 ∈ B, (if b2 < b1 then winPairCount v H b1 b2 else 0))
        + (∑ b2 ∈ B, (if b1 < b2 then winPairCount v H b1 b2 else 0)) := by
    intro b1 hb1
    have h1 : (∑ b2 ∈ B.erase b1, winPairCount v H b1 b2)
        = ∑ b2 ∈ B, (if b2 ≠ b1 then winPairCount v H b1 b2 else 0) := by
      rw [← Finset.filter_ne', Finset.sum_filter]
    rw [h1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b2 _
    rcases lt_trichotomy b2 b1 with h | h | h
    · rw [if_pos (ne_of_lt h), if_pos h, if_neg (by omega : ¬ b1 < b2), add_zero]
    · rw [if_neg (by omega : ¬ b2 ≠ b1), if_neg (by omega : ¬ b2 < b1),
        if_neg (by omega : ¬ b1 < b2), add_zero]
    · rw [if_pos (ne_of_gt h), if_neg (by omega : ¬ b2 < b1), if_pos h, zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hlow : (∑ b1 ∈ B, ∑ b2 ∈ B, (if b2 < b1 then winPairCount v H b1 b2 else 0))
      = ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 < p.2), winPairCount v H p.2 p.1 := by
    rw [Finset.sum_comm, Finset.sum_filter, Finset.sum_product]
  have hhigh : (∑ b1 ∈ B, ∑ b2 ∈ B, (if b1 < b2 then winPairCount v H b1 b2 else 0))
      = ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 < p.2), winPairCount v H p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hlow, hhigh,
    Finset.sum_congr rfl (fun p _ => winPairCount_symm v H p.2 p.1), ← two_mul]
  congr 1
  have hval : ∀ p ∈ (B ×ˢ B).filter (fun p => p.1 < p.2),
      winPairCount v H p.1 p.2 = H - min (p.2 - p.1) (v - (p.2 - p.1)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hlt⟩ := hp
    have hp1' : p.1 < v := Finset.mem_range.mp (hB hp1)
    have hp2' : p.2 < v := Finset.mem_range.mp (hB hp2)
    unfold winPairCount
    rw [count_window_pair hv hp1' hp2' (by omega : p.1 ≠ p.2) hH2]
    have e1 : (p.2 + v - p.1) % v = p.2 - p.1 := by
      have he : p.2 + v - p.1 = v + (p.2 - p.1) := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have e2 : (p.1 + v - p.2) % v = v - (p.2 - p.1) := by
      rw [Nat.mod_eq_of_lt (by omega : p.1 + v - p.2 < v)]
      omega
    rw [e1, e2]
  rw [Finset.sum_congr rfl hval]
  have hinj : ∀ p ∈ (B ×ˢ B).filter (fun p => p.1 < p.2),
      ∀ q ∈ (B ×ˢ B).filter (fun p => p.1 < p.2),
        p.2 - p.1 = q.2 - q.1 → p = q := by
    intro p hp q hq h
    simp only [Finset.mem_filter, Finset.mem_product] at hp hq
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    obtain ⟨⟨hc, hd⟩, hcd⟩ := hq
    exact Prod.ext_iff.mpr (hS p.1 p.2 q.1 q.2 ha hb hc hd hab hcd h)
  have himg : ((B ×ˢ B).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)
      = posDiffs B := rfl
  have hsumimg := Finset.sum_image (s := (B ×ˢ B).filter (fun p => p.1 < p.2))
    (g := fun p => p.2 - p.1) (f := fun δ => H - min δ (v - δ)) hinj
  rw [himg] at hsumimg
  rw [← hsumimg]
  exact sum_defect_group hB hv hH2

/-- **Generalized window variance (§3).** For Sidon `B`,
`∑_c (X_c - mH/v)² = (m-1)H(1-H/v) + H²[1-(m²-m+1)/v] + 2∑_{d<H}(H-d)(r_B(d)-1)`.
The middle term is the correction that vanishes exactly at the matched modulus. -/
theorem window_variance {B : Finset ℕ} {v H : ℕ} (hS : Sidon B) (hB : B ⊆ Finset.range v)
    (hv : Odd v) (hH : 1 ≤ H) (hH2 : H ≤ (v + 1) / 2) :
    ∑ c ∈ Finset.range v, ((winCount B v H c : ℚ) - B.card * H / v) ^ 2
      = (B.card - 1) * H * (1 - H / v) + H ^ 2 * (1 - (B.card ^ 2 - B.card + 1) / v)
        + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℚ) * ((rB B v d : ℚ) - 1) := by
  have hvpos : 0 < v := by rcases hv with ⟨k, hk⟩; omega
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hvpos.ne'
  have hsum1 : (∑ c ∈ Finset.range v, (winCount B v H c : ℚ)) = ((B.card * H : ℕ) : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (sum_winCount hB hvpos (by omega : H ≤ v))
    rwa [Nat.cast_sum] at h
  have hsum2 : (∑ c ∈ Finset.range v, ((winCount B v H c : ℚ)) ^ 2)
      = ((B.card * H + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), (H - d) * rB B v d : ℕ) : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (sum_winCount_sq hS hB hv hH hH2)
    rw [Nat.cast_sum] at h
    simp_rw [Nat.cast_pow] at h
    exact h
  have hcenter : ∑ c ∈ Finset.range v, ((winCount B v H c : ℚ) - B.card * H / v) ^ 2
      = (∑ c ∈ Finset.range v, ((winCount B v H c : ℚ)) ^ 2) - (B.card * H) ^ 2 / v := by
    have hexpand : ∀ c ∈ Finset.range v,
        ((winCount B v H c : ℚ) - B.card * H / v) ^ 2
          = ((winCount B v H c : ℚ)) ^ 2 - 2 * (B.card * H / v) * (winCount B v H c : ℚ)
            + (B.card * H / v) ^ 2 := by
      intro c _
      ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum1]
    push_cast
    field_simp
    ring
  rw [hcenter, hsum2]
  push_cast
  have hdef : ∀ d ∈ Finset.Icc 1 (H - 1),
      ((H - d : ℕ) : ℚ) * ((rB B v d : ℚ) - 1)
        = ((H - d : ℕ) : ℚ) * (rB B v d : ℚ) - ((H - d : ℕ) : ℚ) := by
    intro d _
    ring
  rw [Finset.sum_congr rfl hdef, Finset.sum_sub_distrib, sum_triangular H hH]
  field_simp
  ring

/-- **Matched-modulus variance (§3).** At `v = m(m-1)+1` the correction term
vanishes: `∑_c (X_c - mH/v)² = (m-1)H(1-H/v) + 2∑_{d<H}(H-d)(r_B(d)-1)`. -/
theorem window_variance_matched {B : Finset ℕ} {v H : ℕ} (hS : Sidon B)
    (hB : B ⊆ Finset.range v) (hv : Odd v) (hH : 1 ≤ H) (hH2 : H ≤ (v + 1) / 2)
    (hm : v = B.card * (B.card - 1) + 1) :
    ∑ c ∈ Finset.range v, ((winCount B v H c : ℚ) - B.card * H / v) ^ 2
      = (B.card - 1) * H * (1 - H / v)
        + 2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((H - d : ℕ) : ℚ) * ((rB B v d : ℚ) - 1) := by
  rw [window_variance hS hB hv hH hH2]
  have hvpos : 0 < v := by rcases hv with ⟨k, hk⟩; omega
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hvpos.ne'
  have hmid : (B.card ^ 2 - B.card + 1 : ℚ) / v = 1 := by
    have hcast : ((B.card * (B.card - 1) + 1 : ℕ) : ℚ)
        = B.card ^ 2 - B.card + 1 := by
      rcases Nat.eq_zero_or_pos B.card with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul,
          Nat.cast_sub (show (1 : ℕ) ≤ B.card by omega), Nat.cast_one]
        ring
    rw [← hcast, ← hm, div_self hvq]
  rw [hmid]
  ring

/-! ### §4. The bridge is dead: translations -/

/-- `D` is a perfect cyclic difference set mod `v`: every nonzero residue
occurs exactly once as an ordered difference of two elements of `D`. -/
def PerfectDiffSet (D : Finset ℕ) (v : ℕ) : Prop :=
  ∀ δ ∈ Finset.Icc 1 (v - 1), ∃! p : ℕ × ℕ,
    p.1 ∈ D ∧ p.2 ∈ D ∧ (p.2 + v - p.1) % v = δ

/-- The translate of `D` by `t`, read in `[0, v-1]`. -/
def translate (D : Finset ℕ) (v t : ℕ) : Finset ℕ :=
  D.image (fun x => (x + t) % v)

/-- `L_t(h)`: number of `d ∈ [1, h]` missing from the positive differences
of the translate `B_t`. -/
def holesAt (D : Finset ℕ) (v t h : ℕ) : ℕ :=
  ((Finset.Icc 1 h).filter (fun d => d ∉ posDiffs (translate D v t))).card

/-- If two points of `[0, v)` translate to points `a < b` with `b - a = d`,
their cyclic difference is `d`. Proved by casing on whether each
translate wraps the cut, so `omega` only ever sees linear goals. -/
lemma cyclic_diff_of_translate {x y t d v : ℕ} (hx : x < v) (hy : y < v)
    (ht : t < v) (hd : d < v)
    (hlt : (x + t) % v < (y + t) % v)
    (hsub : (y + t) % v - (x + t) % v = d) :
    (y + v - x) % v = d := by
  have hvpos : 0 < v := by omega
  have e1 : (x + t) % v = if x + t < v then x + t else x + t - v := by
    by_cases h : x + t < v
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have he : x + t = v + (x + t - v) := by omega
      conv_lhs => rw [he]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have e2 : (y + t) % v = if y + t < v then y + t else y + t - v := by
    by_cases h : y + t < v
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have he : y + t = v + (y + t - v) := by omega
      conv_lhs => rw [he]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2] at hlt hsub
  by_cases hxt : x + t < v <;> by_cases hyt : y + t < v <;>
    simp only [hxt, hyt, if_true, if_false] at hlt hsub
  · have he : y + v - x = v + d := by omega
    rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt hd]
  · have he : y + v - x = 2 * v + d := by omega
    rw [he]
    have h2v : 2 * v + d = v + (v + d) := by omega
    rw [h2v, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt hd]
  · have he : y + v - x = d := by omega
    rw [he, Nat.mod_eq_of_lt hd]
  · have he : y + v - x = v + d := by omega
    rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt hd]

/-- For the unique pair `(p, q)` of cyclic difference `d`, the integer
difference `d` is realized in the translate `B_t` iff `(p + t) % v < v - d`
(i.e. iff the pair does not wrap the cut). -/
lemma mem_posDiffs_translate_iff {D : Finset ℕ} {v d : ℕ}
    (hD : PerfectDiffSet D v) (hDsub : D ⊆ Finset.range v)
    (hv : Odd v) (hd : d ∈ Finset.Icc 1 ((v - 1) / 2)) :
    ∃ p : ℕ, p ∈ D ∧ (p + d) % v ∈ D ∧
      ∀ t : ℕ, t < v → (d ∈ posDiffs (translate D v t) ↔ (p + t) % v < v - d) := by
  have hvpos : 0 < v := by rcases hv with ⟨k, hk⟩; omega
  have hd' : d ∈ Finset.Icc 1 (v - 1) := by
    simp only [Finset.mem_Icc] at hd ⊢; omega
  obtain ⟨⟨p, q⟩, ⟨hpD, hqD, hpq⟩, huniq⟩ := hD d hd'
  have hpq' : (q + v - p) % v = d := hpq
  have hp : p < v := Finset.mem_range.mp (hDsub hpD)
  have hq : q < v := Finset.mem_range.mp (hDsub hqD)
  simp only [Finset.mem_Icc] at hd
  obtain ⟨hd1, hd2⟩ := hd
  have hqeq : q = (p + d) % v := by
    rcases le_total q p with h | h
    · have hqp : q ≠ p := by
        intro hqe
        subst hqe
        rw [Nat.add_sub_cancel_left, Nat.mod_self] at hpq'
        omega
      have e : (q + v - p) % v = q + v - p := Nat.mod_eq_of_lt (by omega)
      rw [e] at hpq'
      have hqd : p + d = q + v := by omega
      rw [hqd, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
    · have e : (q + v - p) % v = q - p := by
        have he : q + v - p = v + (q - p) := by omega
        rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e] at hpq'
      have hqd : p + d = q := by omega
      rw [hqd, Nat.mod_eq_of_lt hq]
  refine ⟨p, hpD, hqeq ▸ hqD, ?_⟩
  intro t ht
  constructor
  · intro hdmem
    have hdmem' : d ∈ (((translate D v t ×ˢ translate D v t).filter
        (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)) := hdmem
    obtain ⟨⟨a, b⟩, hmem, hdiff⟩ := Finset.mem_image.mp hdmem'
    obtain ⟨hmem', hab⟩ := Finset.mem_filter.mp hmem
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem'
    have hab' : a < b := hab
    have hdiff' : b - a = d := hdiff
    obtain ⟨x, hxD, hxa⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hyD, hyb⟩ := Finset.mem_image.mp hb
    have hx : x < v := Finset.mem_range.mp (hDsub hxD)
    have hy : y < v := Finset.mem_range.mp (hDsub hyD)
    have hlt : (x + t) % v < (y + t) % v := by omega
    have hsub : (y + t) % v - (x + t) % v = d := by omega
    have hcyc := cyclic_diff_of_translate hx hy ht (by omega : d < v) hlt hsub
    have hxy : (x, y) = (p, q) := huniq (x, y) ⟨hxD, hyD, hcyc⟩
    have hxp : x = p := congrArg Prod.fst hxy
    have hbv : b < v := by
      show (a, b).2 < v
      rw [← hyb]
      exact Nat.mod_lt _ hvpos
    rw [← hxp, hxa]
    omega
  · intro hlt
    have hmem1 : (p + t) % v ∈ translate D v t :=
      Finset.mem_image.mpr ⟨p, hpD, rfl⟩
    have hmem2 : (p + t) % v + d ∈ translate D v t := by
      have hqmem : (q + t) % v ∈ translate D v t :=
        Finset.mem_image.mpr ⟨q, hqD, rfl⟩
      have hqt : (q + t) % v = (p + t) % v + d := by
        rw [hqeq]
        have e1 : ((p + d) % v + t) % v = (p + d + t) % v := by
          rw [Nat.add_mod ((p + d) % v) t v, Nat.mod_mod, ← Nat.add_mod (p + d) t v]
        have e2 : (p + d + t) % v = ((p + t) % v + d) % v := by
          have he : p + d + t = (p + t) + d := by omega
          rw [he, Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < v)]
        have e3 : ((p + t) % v + d) % v = (p + t) % v + d :=
          Nat.mod_eq_of_lt (by omega)
        rw [e1, e2, e3]
      rwa [hqt] at hqmem
    show d ∈ (((translate D v t ×ˢ translate D v t).filter
        (fun p => p.1 < p.2)).image (fun p => p.2 - p.1))
    apply Finset.mem_image.mpr
    refine ⟨((p + t) % v, (p + t) % v + d), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨hmem1, hmem2⟩, ?_⟩
      show (p + t) % v < (p + t) % v + d
      omega
    · show (p + t) % v + d - (p + t) % v = d
      omega

/-- For a perfect `D`, exactly `d` translates miss the difference `d`:
those with `(p + t) % v ≥ v - d`, counted via the bijection `t ↦ (p + t) % v`. -/
lemma count_missing_translate {D : Finset ℕ} {v d : ℕ}
    (hD : PerfectDiffSet D v) (hDsub : D ⊆ Finset.range v)
    (hv : Odd v) (hd : d ∈ Finset.Icc 1 ((v - 1) / 2)) :
    ((Finset.range v).filter (fun t => d ∉ posDiffs (translate D v t))).card = d := by
  have hvpos : 0 < v := by rcases hv with ⟨k, hk⟩; omega
  obtain ⟨p, hpD, _, hiff⟩ := mem_posDiffs_translate_iff hD hDsub hv hd
  have hp : p < v := Finset.mem_range.mp (hDsub hpD)
  simp only [Finset.mem_Icc] at hd
  obtain ⟨hd1, hd2⟩ := hd
  have hbij : ((Finset.range v).filter (fun t => d ∉ posDiffs (translate D v t))).card
      = ((Finset.range v).filter (fun s => v - d ≤ s)).card := by
    apply Finset.card_bij (fun t _ => (p + t) % v)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      obtain ⟨ht1, ht2⟩ := ht
      refine ⟨Nat.mod_lt _ hvpos, ?_⟩
      have hnot : ¬ (p + t) % v < v - d := fun hlt => ht2 ((hiff t ht1).mpr hlt)
      omega
    · intro t1 ht1 t2 ht2 h
      simp only [Finset.mem_filter, Finset.mem_range] at ht1 ht2
      have inv : ∀ t : ℕ, t < v → ((p + t) % v + v - p) % v = t := by
        intro t ht
        rcases lt_or_ge (p + t) v with hpt | hpt
        · rw [Nat.mod_eq_of_lt hpt]
          have he : p + t + v - p = v + t := by omega
          rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
        · have e : (p + t) % v = p + t - v := by
            have he : p + t = v + (p + t - v) := by omega
            conv_lhs => rw [he]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [e]
          have he : p + t - v + v - p = t := by omega
          rw [he, Nat.mod_eq_of_lt ht]
      have e1 := inv t1 ht1.1
      have e2 := inv t2 ht2.1
      rw [h] at e1
      exact e1.symm.trans e2
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      obtain ⟨hs1, hs2⟩ := hs
      have e : (p + ((s + v - p) % v)) % v = s := by
        rcases le_total p s with h | h
        · have e1 : (s + v - p) % v = s - p := by
            have he : s + v - p = v + (s - p) := by omega
            rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [e1]
          have e2 : p + (s - p) = s := by omega
          rw [e2, Nat.mod_eq_of_lt hs1]
        · by_cases hsp : s = p
          · have e1 : (s + v - p) % v = 0 := by
              rw [hsp]
              have h1 : p + v - p = v := by omega
              rw [h1, Nat.mod_self]
            rw [e1, Nat.add_zero, Nat.mod_eq_of_lt hp]
            exact hsp.symm
          · have e1 : (s + v - p) % v = s + v - p := Nat.mod_eq_of_lt (by omega)
            rw [e1]
            have e2 : p + (s + v - p) = v + s := by omega
            rw [e2, Nat.add_mod_left, Nat.mod_eq_of_lt hs1]
      refine ⟨(s + v - p) % v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hvpos, ?_⟩
        intro hdmem
        have hlt := (hiff ((s + v - p) % v) (Nat.mod_lt _ hvpos)).mp hdmem
        rw [e] at hlt
        omega
      · exact e
  rw [hbij]
  have hIco : (Finset.range v).filter (fun s => v - d ≤ s) = Finset.Ico (v - d) v := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hIco, Nat.card_Ico]
  omega

/-- `∑_{d=1}^{h} d = h(h+1)/2` (doubled, over ℕ). -/
lemma sum_Icc_one (h : ℕ) : (∑ d ∈ Finset.Icc 1 h, d) * 2 = h * (h + 1) := by
  have h2 : (∑ d ∈ Finset.Icc 1 h, d) = ∑ k ∈ Finset.range (h + 1), k := by
    have hIcc : Finset.Icc 1 h = Finset.Ico 1 (h + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have e1 : h + 1 - 1 = h := by omega
    rw [e1, Finset.sum_range_succ', add_zero]
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [h2, Finset.sum_range_id_mul_two]
  exact Nat.mul_comm _ _

/-- **Translation average (§4).** For a perfect cyclic difference set `D`,
`∑_t L_t(h) = h(h+1)/2`: each `d ≤ h` is missed by exactly `d` translates. -/
theorem translation_average {D : Finset ℕ} {v h : ℕ}
    (hD : PerfectDiffSet D v) (hDsub : D ⊆ Finset.range v)
    (hv : Odd v) (hh : h ≤ (v - 1) / 2) :
    ∑ t ∈ Finset.range v, holesAt D v t h = h * (h + 1) / 2 := by
  have hvpos : 0 < v := by rcases hv with ⟨k, hk⟩; omega
  have hexp : ∀ t ∈ Finset.range v, holesAt D v t h
      = ∑ d ∈ Finset.Icc 1 h, (if d ∉ posDiffs (translate D v t) then (1 : ℕ) else 0) := by
    intro t _
    unfold holesAt
    rw [Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hcount : ∀ d ∈ Finset.Icc 1 h,
      (∑ t ∈ Finset.range v, (if d ∉ posDiffs (translate D v t) then (1 : ℕ) else 0)) = d := by
    intro d hd
    rw [Finset.sum_boole]
    apply count_missing_translate hD hDsub hv
    simp only [Finset.mem_Icc] at hd ⊢
    omega
  rw [Finset.sum_congr rfl hcount]
  have htri2 := sum_Icc_one h
  omega

/-- **Translation average, divided form (§4).**
`(1/v)∑_t L_t(h) = h(h+1)/(2v)`. -/
theorem translation_average_div {D : Finset ℕ} {v h : ℕ}
    (hD : PerfectDiffSet D v) (hDsub : D ⊆ Finset.range v)
    (hv : Odd v) (hh : h ≤ (v - 1) / 2) (hvpos : 0 < v) :
    (∑ t ∈ Finset.range v, (holesAt D v t h : ℚ)) / v = h * (h + 1) / (2 * v) := by
  have hsum := translation_average hD hDsub hv hh
  have hsum' := congrArg (Nat.cast : ℕ → ℚ) hsum
  rw [Nat.cast_sum] at hsum'
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hvpos.ne'
  have hdvd : 2 ∣ h * (h + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self h)
  have hcast : ((h * (h + 1) / 2 : ℕ) : ℚ) = (h : ℚ) * (h + 1) / 2 := by
    rw [Nat.cast_div hdvd (by norm_num : (2 : ℚ) ≠ 0), Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
  rw [hsum', hcast]
  field_simp

#print axioms CyclicDefects.defect_balance
#print axioms CyclicDefects.defect_balance_matched
#print axioms CyclicDefects.defect_balance_le
#print axioms CyclicDefects.window_variance
#print axioms CyclicDefects.window_variance_matched
#print axioms CyclicDefects.translation_average
#print axioms CyclicDefects.translation_average_div

end CyclicDefects
