/-
  Anchored153.lean — core-only finite shadow of the Sidon Joint-2 /
  Erdős 153 anchored-certificate bridge.  No Mathlib, Nat-scaled.

  Labels (exact):
  * PURE (this file): the finite inequalities below, once compiled.
  * OPEN: Joint 1, Joint 2, the anchored certificate at profile demand,
    and every epsilon / coefficient consequence.  Nothing here proves
    any of those; this is the finite PSD / charge shadow only.

  Model.  `l : List Nat` is a list of anchored window counts
  `c_s = |A ∩ (s + W)|` over anchors `s ∈ S`, each `c_s ≤ W`.
  The naive budget is `|S| * W` for `sum l` and `W * sum l` for the
  quadratic (diagonal Gram) charge `sumSq l`.
  For two anchors, `a, b` are the diagonal Gram entries and `g` is the
  off-diagonal Gram entry `|{x ∈ W : x + s ∈ A ∧ x + t ∈ A}|`.
  Sidon caps `g ≤ 1` for `s ≠ t` (a repeated anchored pair would be a
  repeated difference); the naive cap is only `g ≤ W`.
-/

namespace Anchored153

/-- Sum of anchored window counts. -/
def sum : List Nat → Nat
  | [] => 0
  | c :: l => c + sum l

/-- Quadratic anchored charge `Σ c_s^2` (diagonal Gram charge). -/
def sumSq : List Nat → Nat
  | [] => 0
  | c :: l => c * c + sumSq l

/-- Naive budget: every anchored count is at most the window length. -/
theorem sum_le_length_mul (W : Nat) :
    ∀ l : List Nat, (∀ c ∈ l, c ≤ W) → sum l ≤ l.length * W := by
  intro l
  induction l with
  | nil => intro _; exact Nat.zero_le _
  | cons c l ih =>
      intro h
      have hc : c ≤ W := h c List.mem_cons_self
      have hl : sum l ≤ l.length * W :=
        ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      have hlen : (c :: l).length * W = W + l.length * W := by
        simp [Nat.succ_mul, Nat.add_comm]
      rw [hlen]
      exact Nat.add_le_add hc hl

/-- Quadratic charge is at most `W` times the linear charge:
    the diagonal-PSD / Gershgorin row bound in finite shadow form. -/
theorem sumSq_le_mul_sum (W : Nat) :
    ∀ l : List Nat, (∀ c ∈ l, c ≤ W) → sumSq l ≤ W * sum l := by
  intro l
  induction l with
  | nil => intro _; exact Nat.zero_le _
  | cons c l ih =>
      intro h
      have hc : c ≤ W := h c List.mem_cons_self
      have hl : sumSq l ≤ W * sum l :=
        ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      have hcc : c * c ≤ W * c := Nat.mul_le_mul hc (Nat.le_refl c)
      have hdist : W * sum (c :: l) = W * c + W * sum l := Nat.mul_add W c (sum l)
      rw [hdist]
      exact Nat.add_le_add hcc hl

/-- Strictness: one genuinely partial anchored window
    (`0 < c < W`) makes the quadratic charge strictly beat the naive
    budget `W * sum l`.  Full windows (`c = W`) and empty windows
    (`c = 0`) are exactly the boundary cases with no strict gain. -/
theorem sumSq_lt_mul_sum_of_partial (W : Nat) :
    ∀ l : List Nat, (∀ c ∈ l, c ≤ W) →
      (∃ c ∈ l, 0 < c ∧ c < W) → sumSq l < W * sum l := by
  intro l
  induction l with
  | nil =>
      intro _ h
      obtain ⟨c, hc, -⟩ := h
      cases hc
  | cons c l ih =>
      intro h hpartial
      have hc : c ≤ W := h c List.mem_cons_self
      have htail : ∀ x ∈ l, x ≤ W :=
        fun x hx => h x (List.mem_cons_of_mem c hx)
      have hle_tail : sumSq l ≤ W * sum l := sumSq_le_mul_sum W l htail
      have hdist : W * sum (c :: l) = W * c + W * sum l := Nat.mul_add W c (sum l)
      obtain ⟨d, hd, hdpos, hdlt⟩ := hpartial
      rcases List.mem_cons.mp hd with rfl | hdmem
      · -- The head window itself is partial: `c * c < W * c`.
        obtain ⟨e, he⟩ : ∃ e, W = d + e := ⟨W - d, by omega⟩
        have hepos : 0 < e := by omega
        have hstrict : d * d < W * d := by
          rw [he, Nat.add_mul]
          have hpos : 0 < e * d := Nat.mul_pos hepos hdpos
          omega
        rw [hdist]
        exact Nat.add_lt_add_of_lt_of_le hstrict hle_tail
      · -- A tail window is partial: strictness propagates through the head.
        have hlt_tail : sumSq l < W * sum l :=
          ih htail ⟨d, hdmem, hdpos, hdlt⟩
        have hcc : c * c ≤ W * c := Nat.mul_le_mul hc (Nat.le_refl c)
        rw [hdist]
        exact Nat.add_lt_add_of_le_of_lt hcc hlt_tail

/-- Two-window Gram PSD shadow: the off-diagonal entry, bounded by
    both diagonal entries (intersection ⊆ each window), satisfies the
    determinant condition `g * g ≤ a * b`. -/
theorem gram_det_nonneg_shadow {a b g : Nat} (hga : g ≤ a) (hgb : g ≤ b) :
    g * g ≤ a * b :=
  Nat.mul_le_mul hga hgb

/-- Two-window PSD quadratic-form shadow: `2 * a * b ≤ a * a + b * b`.
    This is the `[[1,-1],[-1,1]]` PSD test applied to `(a, b)`. -/
theorem two_mul_le_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have h1 : 2 * a * (a + d) = a * a + (a * a + (a * d + a * d)) := by
      rw [Nat.two_mul, Nat.add_mul, Nat.mul_add]; omega
    have h2 : (a + d) * (a + d) = a * a + (a * d + a * d + d * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]; omega
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have h1 : 2 * (b + d) * b = b * b + (b * b + (b * d + b * d)) := by
      rw [Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.mul_comm d b]; omega
    have h2 : (b + d) * (b + d) = b * b + (b * d + b * d + d * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b]; omega
    omega

/-- Anchored Sidon charge beats the naive two-window budget.
    Naive: `a, b, g ≤ W` gives charge `a + b + 2g ≤ 4W`.
    Sidon: the anchored off-diagonal cap `g ≤ 1` gives `≤ 2W + 2`,
    strictly below `4W` as soon as `W > 1`.  `W = 1` is the exact
    boundary where the two budgets coincide. -/
theorem anchored_two_charge_le {W a b g : Nat}
    (ha : a ≤ W) (hb : b ≤ W) (hg : g ≤ 1) :
    a + b + 2 * g ≤ 2 * W + 2 := by omega

theorem anchored_two_charge_lt_naive {W a b g : Nat}
    (ha : a ≤ W) (hb : b ≤ W) (hg : g ≤ 1) (hW : 1 < W) :
    a + b + 2 * g < 4 * W := by omega

/-- Boundary control, in Lean: at `W = 1` there is no strict gain;
    the Sidon budget `2W + 2` equals the naive budget `4W`. -/
theorem boundary_W_eq_one : 2 * 1 + 2 = 4 * 1 := rfl

/-- Boundary control, in Lean: a single full window saturates
    `sumSq = W * sum` (no strict gain without a partial window). -/
theorem boundary_full_window (W : Nat) : sumSq [W] = W * sum [W] := by
  simp [sumSq, sum]

end Anchored153

#print axioms Anchored153.sum_le_length_mul
#print axioms Anchored153.sumSq_le_mul_sum
#print axioms Anchored153.sumSq_lt_mul_sum_of_partial
#print axioms Anchored153.gram_det_nonneg_shadow
#print axioms Anchored153.two_mul_le_add_sq
#print axioms Anchored153.anchored_two_charge_le
#print axioms Anchored153.anchored_two_charge_lt_naive
