import Mathlib

/-!
# Box-coverage logic for the middle-strip certificate

The middle-strip replay (`middle-strip.mjs`, commit 50767eb) bisects the integer box
`[B/4, ⌊4B/5⌋+1] × [0, B]`, `B = 3·2^18`, in units of `1/B` for `(m, q)`.
This file kernel-checks the *combinatorial* part of that certificate:

* the recorded bisection tree (244 accepted leaves, 5 pruned leaves) is well formed;
* every pruned leaf violates the necessary cap condition `q²(1-m) ≤ m` at every point;
* hence every real `(m, q)` with `1/4 ≤ m ≤ 4/5`, `0 ≤ q ≤ 1`, `q²(1-m) ≤ m` lies in one of
  the 244 accepted closed boxes.

It does NOT check that each accepted box passes the analytic acceptance test (the directed
half-moment and dual-probe comparison); that is replayed separately in ball arithmetic.
The tree is regenerated from the leaf list emitted by the original checker, using the same
deterministic split rule (split the wider side at `⌊(lo+hi)/2⌋`).
-/

namespace SplitTailCover

/-- Scale: `m = M/B`, `q = Q/B`. -/
def B : Nat := 786432

structure Box where
  ml : Nat
  mr : Nat
  ql : Nat
  qr : Nat
deriving DecidableEq, Repr

inductive Tree where
  | acc : Tree
  | prn : Tree
  | sm : Nat → Tree → Tree → Tree
  | sq : Nat → Tree → Tree → Tree

/-- Pruning test from the checker: `ql²(B - mr) > mr·B²`, with `mr ≤ B`. -/
def pruneOK (b : Box) : Bool :=
  decide (b.mr ≤ B) && decide (B * B * b.mr < b.ql * b.ql * (B - b.mr))

def check : Box → Tree → Bool
  | _, .acc => true
  | b, .prn => pruneOK b
  | b, .sm c l r => decide (b.ml ≤ c) && decide (c ≤ b.mr) &&
      check ⟨b.ml, c, b.ql, b.qr⟩ l && check ⟨c, b.mr, b.ql, b.qr⟩ r
  | b, .sq c l r => decide (b.ql ≤ c) && decide (c ≤ b.qr) &&
      check ⟨b.ml, b.mr, b.ql, c⟩ l && check ⟨b.ml, b.mr, c, b.qr⟩ r

def accLeaves : Box → Tree → List Box
  | b, .acc => [b]
  | _, .prn => []
  | b, .sm c l r => accLeaves ⟨b.ml, c, b.ql, b.qr⟩ l ++ accLeaves ⟨c, b.mr, b.ql, b.qr⟩ r
  | b, .sq c l r => accLeaves ⟨b.ml, b.mr, b.ql, c⟩ l ++ accLeaves ⟨b.ml, b.mr, c, b.qr⟩ r

/-- Closed-box membership of a real point `(m, q)`. -/
def Mem (b : Box) (m q : ℝ) : Prop :=
  (b.ml : ℝ) ≤ B * m ∧ B * m ≤ b.mr ∧ (b.ql : ℝ) ≤ B * q ∧ B * q ≤ b.qr

theorem prune_sound {b : Box} (h : pruneOK b = true) {m q : ℝ} (hb : Mem b m q) :
    m < q ^ 2 * (1 - m) := by
  simp only [pruneOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hmr, hlt⟩ := h
  obtain ⟨-, h2, h3, -⟩ := hb
  have hB : (0:ℝ) < B := by norm_num [B]
  have hlt' : (B:ℝ) * B * b.mr < (b.ql:ℝ) * b.ql * ((B:ℝ) - b.mr) := by
    have := (Nat.cast_lt (α := ℝ)).2 hlt
    push_cast [Nat.cast_sub hmr] at this
    linarith
  have hmrB : (b.mr : ℝ) ≤ B := by exact_mod_cast hmr
  have hql0 : (0:ℝ) ≤ b.ql := by positivity
  have hQ : (b.ql:ℝ) * b.ql ≤ (B * q) * (B * q) := mul_le_mul h3 h3 hql0 (by linarith)
  have hS : (B:ℝ) - b.mr ≤ B - B * m := by linarith
  have hS0 : (0:ℝ) ≤ B - b.mr := by linarith
  have h4 : (b.ql:ℝ) * b.ql * ((B:ℝ) - b.mr) ≤ (B * q) * (B * q) * (B - B * m) :=
    mul_le_mul hQ hS hS0 (mul_self_nonneg _)
  have h5 : (B:ℝ) * B * (B * m) ≤ B * B * b.mr :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have key : (B:ℝ) * B * B * m < (B:ℝ) * B * B * (q ^ 2 * (1 - m)) := by
    nlinarith
  have hB3 : (0:ℝ) < B * B * B := by positivity
  exact lt_of_mul_lt_mul_left key hB3.le

theorem check_sound : ∀ (T : Tree) (b : Box), check b T = true → ∀ m q : ℝ, Mem b m q →
    q ^ 2 * (1 - m) ≤ m → ∃ b' ∈ accLeaves b T, Mem b' m q
  | .acc, b, _, m, q, hm, _ => ⟨b, by simp [accLeaves], hm⟩
  | .prn, b, h, m, q, hm, hf => absurd hf (not_le.2 (prune_sound h hm))
  | .sm c l r, b, h, m, q, hm, hf => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨_, _⟩, hl⟩, hr⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := hm
      by_cases hc : B * m ≤ (c : ℝ)
      · obtain ⟨b', hb', hm'⟩ := check_sound l _ hl m q ⟨h1, hc, h3, h4⟩ hf
        exact ⟨b', by simp [accLeaves, hb'], hm'⟩
      · obtain ⟨b', hb', hm'⟩ := check_sound r _ hr m q ⟨(not_le.1 hc).le, h2, h3, h4⟩ hf
        exact ⟨b', by simp [accLeaves, hb'], hm'⟩
  | .sq c l r, b, h, m, q, hm, hf => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨_, _⟩, hl⟩, hr⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := hm
      by_cases hc : B * q ≤ (c : ℝ)
      · obtain ⟨b', hb', hm'⟩ := check_sound l _ hl m q ⟨h1, h2, h3, hc⟩ hf
        exact ⟨b', by simp [accLeaves, hb'], hm'⟩
      · obtain ⟨b', hb', hm'⟩ := check_sound r _ hr m q ⟨h1, h2, (not_le.1 hc).le, h4⟩ hf
        exact ⟨b', by simp [accLeaves, hb'], hm'⟩

/-- Root box `[B/4, ⌊4B/5⌋+1] × [0, B]` as used by `middle-strip.mjs`. -/
def root : Box := ⟨196608, 629146, 0, 786432⟩

set_option maxRecDepth 100000 in
/-- The bisection tree recorded from the original checker's 249 leaves. -/
def tree : Tree := (Tree.sq 393216 (Tree.sm 412877 (Tree.sq 196608 (Tree.sm 304742 (Tree.sq 98304 (Tree.sm 250675 (Tree.sq 49152 (Tree.sm 223641 (Tree.sq 24576 (Tree.sm 210124 (Tree.sq 12288 (Tree.sm 203366 (Tree.sq 6144 (Tree.sm 199987 (Tree.sq 3072 (Tree.sm 198297 Tree.acc Tree.acc) (Tree.sm 198297 Tree.acc Tree.acc)) Tree.acc) (Tree.sm 199987 (Tree.sq 9216 (Tree.sm 198297 Tree.acc Tree.acc) (Tree.sm 198297 Tree.acc Tree.acc)) Tree.acc)) (Tree.sq 6144 (Tree.sm 206745 Tree.acc Tree.acc) (Tree.sm 206745 Tree.acc Tree.acc))) (Tree.sm 203366 (Tree.sq 18432 (Tree.sm 199987 (Tree.sq 15360 (Tree.sm 198297 Tree.acc Tree.acc) Tree.acc) Tree.acc) (Tree.sm 199987 Tree.acc Tree.acc)) (Tree.sq 18432 (Tree.sm 206745 Tree.acc Tree.acc) Tree.acc))) (Tree.sq 12288 (Tree.sm 216882 Tree.acc Tree.acc) (Tree.sm 216882 Tree.acc Tree.acc))) (Tree.sm 210124 (Tree.sq 36864 (Tree.sm 203366 (Tree.sq 30720 (Tree.sm 199987 Tree.acc Tree.acc) (Tree.sm 199987 Tree.acc Tree.acc)) (Tree.sq 30720 Tree.acc Tree.acc)) (Tree.sm 203366 (Tree.sq 43008 (Tree.sm 199987 Tree.acc Tree.acc) (Tree.sm 199987 Tree.acc Tree.acc)) Tree.acc)) (Tree.sq 36864 (Tree.sm 216882 Tree.acc Tree.acc) (Tree.sm 216882 Tree.acc Tree.acc)))) (Tree.sq 24576 (Tree.sm 237158 Tree.acc Tree.acc) (Tree.sm 237158 (Tree.sq 36864 Tree.acc Tree.acc) Tree.acc))) (Tree.sm 223641 (Tree.sq 73728 (Tree.sm 210124 (Tree.sq 61440 (Tree.sm 203366 (Tree.sq 55296 Tree.acc Tree.acc) Tree.acc) (Tree.sm 203366 (Tree.sq 67584 Tree.acc Tree.acc) Tree.acc)) (Tree.sq 61440 (Tree.sm 216882 Tree.acc Tree.acc) (Tree.sm 216882 Tree.acc Tree.acc))) (Tree.sm 210124 (Tree.sq 86016 (Tree.sm 203366 Tree.acc Tree.acc) (Tree.sm 203366 Tree.acc Tree.acc)) (Tree.sq 86016 (Tree.sm 216882 Tree.acc Tree.acc) Tree.acc))) (Tree.sq 73728 (Tree.sm 237158 (Tree.sq 61440 Tree.acc Tree.acc) Tree.acc) (Tree.sm 237158 Tree.acc Tree.acc)))) (Tree.sq 49152 (Tree.sm 277708 (Tree.sq 24576 (Tree.sm 264191 Tree.acc Tree.acc) (Tree.sm 264191 Tree.acc Tree.acc)) Tree.acc) (Tree.sm 277708 (Tree.sq 73728 (Tree.sm 264191 Tree.acc Tree.acc) (Tree.sm 264191 Tree.acc Tree.acc)) (Tree.sq 73728 Tree.acc Tree.acc)))) (Tree.sm 250675 (Tree.sq 147456 (Tree.sm 223641 (Tree.sq 122880 (Tree.sm 210124 (Tree.sq 110592 (Tree.sm 203366 Tree.acc Tree.acc) (Tree.sm 203366 Tree.acc Tree.acc)) (Tree.sq 110592 Tree.acc Tree.acc)) (Tree.sm 210124 (Tree.sq 135168 Tree.acc Tree.acc) (Tree.sq 135168 Tree.acc Tree.acc))) (Tree.sq 122880 (Tree.sm 237158 Tree.acc Tree.acc) (Tree.sm 237158 Tree.acc Tree.acc))) (Tree.sm 223641 (Tree.sq 172032 (Tree.sm 210124 (Tree.sq 159744 Tree.acc Tree.acc) Tree.acc) (Tree.sm 210124 (Tree.sq 184320 Tree.acc Tree.acc) Tree.acc)) (Tree.sq 172032 (Tree.sm 237158 Tree.acc Tree.acc) (Tree.sm 237158 Tree.acc Tree.acc)))) (Tree.sq 147456 (Tree.sm 277708 (Tree.sq 122880 (Tree.sm 264191 Tree.acc Tree.acc) Tree.acc) (Tree.sq 122880 Tree.acc Tree.acc)) (Tree.sm 277708 (Tree.sq 172032 Tree.acc Tree.acc) (Tree.sq 172032 Tree.acc Tree.acc))))) (Tree.sq 98304 (Tree.sm 358809 (Tree.sq 49152 (Tree.sm 331775 Tree.acc Tree.acc) (Tree.sm 331775 Tree.acc Tree.acc)) (Tree.sq 49152 (Tree.sm 385843 Tree.acc Tree.acc) (Tree.sm 385843 Tree.acc Tree.acc))) (Tree.sm 358809 (Tree.sq 147456 (Tree.sm 331775 Tree.acc Tree.acc) (Tree.sm 331775 Tree.acc Tree.acc)) (Tree.sq 147456 (Tree.sm 385843 Tree.acc Tree.acc) (Tree.sm 385843 Tree.acc Tree.acc))))) (Tree.sm 304742 (Tree.sq 294912 (Tree.sm 250675 (Tree.sq 245760 (Tree.sm 223641 (Tree.sq 221184 (Tree.sm 210124 (Tree.sq 208896 Tree.acc Tree.acc) Tree.acc) (Tree.sm 210124 (Tree.sq 233472 Tree.acc Tree.acc) Tree.acc)) (Tree.sq 221184 (Tree.sm 237158 Tree.acc Tree.acc) (Tree.sm 237158 Tree.acc Tree.acc))) (Tree.sm 223641 (Tree.sq 270336 (Tree.sm 210124 Tree.acc Tree.acc) (Tree.sm 210124 Tree.acc Tree.acc)) (Tree.sq 270336 Tree.acc Tree.acc))) (Tree.sq 245760 (Tree.sm 277708 (Tree.sq 221184 Tree.acc Tree.acc) Tree.acc) (Tree.sm 277708 (Tree.sq 270336 Tree.acc Tree.acc) Tree.acc))) (Tree.sm 250675 (Tree.sq 344064 (Tree.sm 223641 (Tree.sq 319488 (Tree.sm 210124 Tree.acc Tree.acc) (Tree.sm 210124 Tree.acc Tree.acc)) (Tree.sq 319488 Tree.acc Tree.acc)) (Tree.sm 223641 (Tree.sq 368640 (Tree.sm 210124 Tree.acc Tree.acc) Tree.acc) (Tree.sq 368640 Tree.acc Tree.acc))) (Tree.sq 344064 (Tree.sm 277708 (Tree.sq 319488 Tree.acc Tree.acc) Tree.acc) (Tree.sm 277708 (Tree.sq 368640 Tree.acc Tree.acc) Tree.acc)))) (Tree.sq 294912 (Tree.sm 358809 (Tree.sq 245760 (Tree.sm 331775 Tree.acc Tree.acc) (Tree.sm 331775 Tree.acc Tree.acc)) (Tree.sq 245760 (Tree.sm 385843 Tree.acc Tree.acc) Tree.acc)) (Tree.sm 358809 (Tree.sq 344064 (Tree.sm 331775 Tree.acc Tree.acc) (Tree.sm 331775 Tree.acc Tree.acc)) (Tree.sq 344064 Tree.acc Tree.acc))))) (Tree.sq 196608 (Tree.sm 521011 (Tree.sq 98304 (Tree.sm 466944 (Tree.sq 49152 Tree.acc Tree.acc) Tree.acc) (Tree.sm 466944 (Tree.sq 147456 Tree.acc Tree.acc) Tree.acc)) (Tree.sq 98304 (Tree.sm 575078 Tree.acc Tree.acc) (Tree.sm 575078 Tree.acc Tree.acc))) (Tree.sm 521011 (Tree.sq 294912 (Tree.sm 466944 (Tree.sq 245760 Tree.acc Tree.acc) Tree.acc) (Tree.sm 466944 (Tree.sq 344064 Tree.acc Tree.acc) Tree.acc)) (Tree.sq 294912 (Tree.sm 575078 Tree.acc Tree.acc) (Tree.sm 575078 Tree.acc Tree.acc))))) (Tree.sm 412877 (Tree.sq 589824 (Tree.sm 304742 (Tree.sq 491520 (Tree.sm 250675 (Tree.sq 442368 (Tree.sm 223641 (Tree.sq 417792 Tree.acc Tree.acc) (Tree.sq 417792 Tree.acc Tree.acc)) (Tree.sm 223641 (Tree.sq 466944 Tree.acc Tree.acc) (Tree.sq 466944 Tree.acc Tree.acc))) (Tree.sq 442368 (Tree.sm 277708 (Tree.sq 417792 Tree.acc Tree.acc) Tree.acc) (Tree.sm 277708 Tree.acc Tree.acc))) (Tree.sm 250675 (Tree.sq 540672 (Tree.sm 223641 (Tree.sq 516096 Tree.acc Tree.prn) (Tree.sq 516096 Tree.acc Tree.acc)) Tree.prn) (Tree.sq 540672 Tree.acc Tree.acc))) (Tree.sq 491520 (Tree.sm 358809 (Tree.sq 442368 Tree.acc Tree.acc) (Tree.sq 442368 Tree.acc Tree.acc)) (Tree.sm 358809 (Tree.sq 540672 Tree.acc Tree.acc) (Tree.sq 540672 Tree.acc Tree.acc)))) (Tree.sm 304742 (Tree.sq 688128 (Tree.sm 250675 Tree.prn (Tree.sq 638976 Tree.acc Tree.prn)) Tree.prn) (Tree.sq 688128 (Tree.sm 358809 Tree.acc Tree.acc) Tree.acc))) (Tree.sq 589824 (Tree.sm 521011 (Tree.sq 491520 (Tree.sm 466944 Tree.acc Tree.acc) (Tree.sm 466944 Tree.acc Tree.acc)) (Tree.sq 491520 (Tree.sm 575078 Tree.acc Tree.acc) (Tree.sm 575078 Tree.acc Tree.acc))) (Tree.sm 521011 (Tree.sq 688128 Tree.acc Tree.acc) (Tree.sq 688128 (Tree.sm 575078 Tree.acc Tree.acc) Tree.acc)))))

theorem tree_check : check root tree = true := by decide +kernel

def accepted : List Box := accLeaves root tree

theorem accepted_length : accepted.length = 244 := by decide +kernel

/-- **Coverage.** Every feasible middle-strip parameter point lies in an accepted box. -/
theorem middle_strip_covered (m q : ℝ) (hm0 : 1 / 4 ≤ m) (hm1 : m ≤ 4 / 5) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hf : q ^ 2 * (1 - m) ≤ m) : ∃ b ∈ accepted, Mem b m q := by
  apply check_sound tree root tree_check m q _ hf
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [root, B] <;> push_cast <;> linarith

end SplitTailCover

