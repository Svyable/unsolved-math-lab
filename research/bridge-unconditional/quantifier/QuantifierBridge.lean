/-!
# Owner / location / quantifier bridge — core-only sharpness core

NEW abstract core (no Mathlib, no front-specific mathematics).
It certifies exactly the quantifier shape shared by the Collatz,
Erdős 517, Erdős 257 and Erdős 1201 fronts, and proves that the
three common weakenings do NOT suffice:

* strict descent for *every* bad owner closes the goal
  (`descent_closes`);
* non-strict (`≤`) export is vacuous (`nonstrict_export_vacuous`);
* "good somewhere arbitrarily far out" (density / subsequence /
  liminf-style data) does not imply "good at every owner"
  (`somewhere_not_everywhere`);
* an aggregate (sum/average) bound does not imply a pointwise bound:
  one spike owner can carry the whole budget
  (`aggregate_not_pointwise`);
* unbounded spikes coexist with infinitely-often zero
  (`spikes_coexist_with_zeros`) — limsup data and liminf data are
  independent quantifiers.

Clone inherits this proof *plan* only.  No front inherits status:
each front must still supply, for every bad owner, a location-pinned
witness with strict descent / a uniform bound at that owner.
-/

namespace QuantifierBridge

/-- **The bridge lemma shape (positive direction).**
If every bad owner `n` exports badness to a *strictly smaller*
owner `m < n`, then there are no bad owners.  The three load-bearing
quantifiers are: `∀ n` (every owner, not density/subsequence),
location-pinned `m` (an actual witness for this `n`, not somewhere),
and strict `m < n` (paid, not `≤`). -/
theorem descent_closes {P : Nat → Prop}
    (hstep : ∀ n, ¬ P n → ∃ m, m < n ∧ ¬ P m) : ∀ n, P n := by
  -- Strong induction via a bounded auxiliary statement (core only).
  have aux : ∀ N n, n ≤ N → P n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := Nat.le_zero.mp hn
      subst hn0
      apply Classical.byContradiction
      intro hbad
      obtain ⟨m, hm, -⟩ := hstep 0 hbad
      exact Nat.not_lt_zero m hm
    | succ N ih =>
      intro n hn
      apply Classical.byContradiction
      intro hbad
      obtain ⟨m, hm, hmbad⟩ := hstep n hbad
      have hmN : m ≤ N := by omega
      exact hmbad (ih m hmN)
  intro n
  exact aux n n (Nat.le_refl n)

/-- **Sharpness 1: non-strict export is vacuous.**
Replacing `m < n` by `m ≤ n` makes the hypothesis true for the
everywhere-false predicate (export each owner to itself: a paid-edge
crossing *at* parent rank, a clock that does not tick).  Hence
`≤`-descent can never close any front. -/
theorem nonstrict_export_vacuous :
    ∃ P : Nat → Prop,
      (∀ n, ¬ P n → ∃ m, m ≤ n ∧ ¬ P m) ∧ ¬ ∀ n, P n := by
  refine ⟨fun _ => False, ?_, ?_⟩
  · intro n hn
    exact ⟨n, Nat.le_refl n, hn⟩
  · intro hall
    exact hall 0

/-- **Sharpness 2: somewhere ≠ everywhere.**
"Good at arbitrarily large owners" (the shape of density,
subsequence, and liminf-existence data) does not imply "good at
every owner".  Witness: parity. -/
theorem somewhere_not_everywhere :
    ∃ P : Nat → Prop,
      (∀ N, ∃ n, N ≤ n ∧ P n) ∧ ¬ ∀ n, P n := by
  refine ⟨fun n => n % 2 = 0, ?_, ?_⟩
  · intro N
    refine ⟨2 * N, by omega, by omega⟩
  · intro hall
    have h1 := hall 1
    omega

/-- Sum of `a` over owners `0, …, N-1` (core recursive definition). -/
def sumTo (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumTo a N + a N

/-- A single spike of height `v` at owner `k`, zero elsewhere. -/
def spike (k v : Nat) : Nat → Nat := fun i => if i = k then v else 0

theorem sumTo_spike_eq_zero_of_le {k v : Nat} :
    ∀ {N : Nat}, N ≤ k → sumTo (spike k v) N = 0 := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ N ih =>
    intro hN
    unfold sumTo
    have hne : N ≠ k := by omega
    have h0 : spike k v N = 0 := by
      unfold spike
      rw [ite_eq_right hne]
    rw [h0, Nat.add_zero]
    exact ih (by omega)

theorem sumTo_spike_le (k v N : Nat) : sumTo (spike k v) N ≤ v := by
  induction N with
  | zero => exact Nat.zero_le v
  | succ N ih =>
    unfold sumTo
    by_cases hN : N = k
    · -- The spike is added at this step; every earlier term is zero,
      -- so the earlier sum is zero.  Prove that directly.
      have hzero : sumTo (spike k v) N = 0 :=
        sumTo_spike_eq_zero_of_le (Nat.le_of_eq hN)
      rw [hzero]
      unfold spike
      rw [ite_eq_left hN]
      omega
    · have h0 : spike k v N = 0 := by
        unfold spike
        rw [ite_eq_right hN]
      rw [h0, Nat.add_zero]
      exact ih

/-- **Sharpness 3: aggregate ≠ pointwise.**
For every spike location `k` and every budget `B`, there is a
sequence whose *total* over any initial segment is `≤ B + 1`
(hence average `≤ (B+1)/N`, density-style control) while the value
at the single owner `k` exceeds `B`.  Aggregate/density data cannot
discharge a pointwise obligation at a named owner. -/
theorem aggregate_not_pointwise (k B : Nat) :
    ∃ a : Nat → Nat,
      (∀ N, sumTo a N ≤ B + 1) ∧ B < a k := by
  refine ⟨spike k (B + 1), fun N => sumTo_spike_le k (B + 1) N, ?_⟩
  unfold spike
  rw [ite_eq_left rfl]
  omega

/-- **Sharpness 4: spikes coexist with zeros.**
Unbounded values somewhere (limsup `= ∞` shape) coexist with
infinitely-often zero (liminf `= 0` shape).  Neither quantifier
controls the other; a front needing one must prove that one. -/
theorem spikes_coexist_with_zeros :
    ∃ a : Nat → Nat,
      (∀ B, ∃ i, B < a i) ∧ (∀ N, ∃ j, N ≤ j ∧ a j = 0) := by
  refine ⟨fun n => if n % 2 = 0 then n else 0, ?_, ?_⟩
  · intro B
    refine ⟨2 * (B + 1), ?_⟩
    have h : (2 * (B + 1)) % 2 = 0 := by omega
    dsimp only
    rw [ite_eq_left h]
    omega
  · intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    have h : ¬ ((2 * N + 1) % 2 = 0) := by omega
    dsimp only
    rw [ite_eq_right h]

end QuantifierBridge

#print axioms QuantifierBridge.descent_closes
#print axioms QuantifierBridge.nonstrict_export_vacuous
#print axioms QuantifierBridge.somewhere_not_everywhere
#print axioms QuantifierBridge.aggregate_not_pointwise
#print axioms QuantifierBridge.spikes_coexist_with_zeros
