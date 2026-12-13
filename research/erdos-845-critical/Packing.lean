import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical.Packing

/-- Keep the initial center, then the first center at distance at least L, and repeat. -/
def greedy (L : Nat) : Nat → List Nat → List Nat
  | a, [] => [a]
  | a, x :: xs =>
      if a + L ≤ x then a :: greedy L x xs else greedy L a xs

/-- Each forward step is bounded above by J. Downward steps are allowed. -/
def StepsAtMost (J : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | p, x :: xs => x ≤ p + J ∧ StepsAtMost J x xs

def endpoint : Nat → List Nat → Nat
  | p, [] => p
  | _, x :: xs => endpoint x xs

theorem greedy_nonempty (L a : Nat) (xs : List Nat) :
    greedy L a xs ≠ [] := by
  induction xs generalizing a with
  | nil => simp [greedy]
  | cons x xs ih =>
      simp only [greedy]
      split
      · simp
      · exact ih a

theorem greedy_mem_lower (L a : Nat) (xs : List Nat) :
    ∀ y ∈ greedy L a xs, a ≤ y := by
  induction xs generalizing a with
  | nil => simp [greedy]
  | cons x xs ih =>
      intro y hy
      simp only [greedy] at hy
      split at hy
      next h =>
        simp only [List.mem_cons] at hy
        cases hy with
        | inl hy => omega
        | inr hy =>
            have hh := ih x y hy
            omega
      next _ => exact ih a y hy

theorem greedy_pairwise (L a : Nat) (xs : List Nat) :
    (greedy L a xs).Pairwise (fun x y => x + L ≤ y) := by
  induction xs generalizing a with
  | nil => simp [greedy]
  | cons x xs ih =>
      simp only [greedy]
      split
      next h =>
        apply List.pairwise_cons.mpr
        refine ⟨?_, ih x⟩
        intro y hy
        have hh := greedy_mem_lower L x xs y hy
        omega
      next _ => exact ih a

theorem greedy_sublist (L a : Nat) (xs : List Nat) :
    List.Sublist (greedy L a xs) (a :: xs) := by
  induction xs generalizing a with
  | nil => simp [greedy]
  | cons x xs ih =>
      simp only [greedy]
      split
      · exact List.Sublist.cons_cons a (ih x)
      · exact (ih a).trans (List.Sublist.cons_cons a (List.Sublist.cons x (List.Sublist.refl xs)))

/-- Exact greedy range accounting for the actual selected centers. -/
theorem greedy_span_aux (L J a p : Nat) (xs : List Nat)
    (hL : 0 < L) (hp : p < a + L) (hs : StepsAtMost J p xs) :
    endpoint p xs ≤ a + (greedy L a xs).length * (L + J) := by
  induction xs generalizing a p with
  | nil => simp [endpoint, greedy]; omega
  | cons x xs ih =>
      have hx : x ≤ p + J := hs.1
      have ht : StepsAtMost J x xs := hs.2
      simp only [endpoint, greedy]
      split
      next h =>
        have ht' := ih x x (by omega) ht
        have hover : x ≤ a + (L + J) := by omega
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      next h =>
        exact ih a x (by omega) ht

/-- The size of an actual separated sublist pays for the entire endpoint span. -/
theorem greedy_span_le (L J a : Nat) (xs : List Nat)
    (hL : 0 < L) (hs : StepsAtMost J a xs) :
    endpoint a xs ≤ a + (greedy L a xs).length * (L + J) :=
  greedy_span_aux L J a a xs hL (by omega) hs

/-- Subtraction-free lower bound on the number of selected centers. -/
theorem greedy_count_budget (L J a D : Nat) (xs : List Nat)
    (hL : 0 < L) (hs : StepsAtMost J a xs)
    (hD : a + D ≤ endpoint a xs) :
    D ≤ (greedy L a xs).length * (L + J) := by
  have hb := greedy_span_le L J a xs hL hs
  omega

theorem packing_fixture : greedy 6 0 [1, 4, 6, 7, 12, 15, 19] = [0, 6, 12, 19] := by
  decide

/-- Dropping the step bound breaks the range budget. -/
theorem jump_bound_falsifier :
    ¬ endpoint 0 [100] ≤ 0 + (greedy 6 0 [100]).length * (6 + 3) := by
  decide

/-- Keeping all input centers does not ensure separated bands. -/
theorem separation_falsifier :
    ¬ ([0, 1, 6] : List Nat).Pairwise (fun x y => x + 6 ≤ y) := by
  decide

#print axioms greedy_nonempty
#print axioms greedy_mem_lower
#print axioms greedy_pairwise
#print axioms greedy_sublist
#print axioms greedy_span_aux
#print axioms greedy_span_le
#print axioms greedy_count_budget
#print axioms packing_fixture
#print axioms jump_bound_falsifier
#print axioms separation_falsifier

end Erdos845Critical.Packing
