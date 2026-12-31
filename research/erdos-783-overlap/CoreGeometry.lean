/-
Copyright (c) 2026 Svyable. Released under the MIT license.
Exact product-threshold geometry, proved using Lean Init only.
This module does not assert a reciprocal-cost or incidence estimate.
-/
import Init

namespace Erdos783.Core

/-- Inclusion for predicates on the natural numbers. -/
def Included (B A : Nat → Prop) : Prop := ∀ a, B a → A a

def Large (N : Nat) (A : Nat → Prop) (a : Nat) : Prop :=
  A a ∧ N < a * a

def Pivot (N : Nat) (A : Nat → Prop) (d a : Nat) : Prop :=
  a = d ∨ (A a ∧ N < a * a ∧ N < d * a)

def Separated (N : Nat) (B : Nat → Prop) : Prop :=
  ∀ a, B a → ∀ b, B b → a ≠ b → N < a * b

theorem small_product_le {N a b : Nat}
    (ha : a * a ≤ N) (hb : b * b ≤ N) : a * b ≤ N := by
  cases Nat.le_total a b with
  | inl h => exact Nat.le_trans (Nat.mul_le_mul_right b h) hb
  | inr h => exact Nat.le_trans (Nat.mul_le_mul_left a h) ha

theorem large_product_gt {N a b : Nat}
    (ha : N < a * a) (hb : N < b * b) : N < a * b := by
  cases Nat.le_total a b with
  | inl h => exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left a h)
  | inr h => exact Nat.lt_of_lt_of_le hb (Nat.mul_le_mul_right b h)

theorem large_included (N : Nat) (A : Nat → Prop) :
    Included (Large N A) A :=
  fun _ ha => ha.1

theorem large_separated (N : Nat) (A : Nat → Prop) :
    Separated N (Large N A) := by
  intro a ha b hb _
  exact large_product_gt ha.2 hb.2

theorem pivot_included {N d : Nat} {A : Nat → Prop} (hd : A d) :
    Included (Pivot N A d) A := by
  intro a ha
  cases ha with
  | inl h =>
      cases h
      exact hd
  | inr h => exact h.1

theorem pivot_separated (N : Nat) (A : Nat → Prop) (d : Nat) :
    Separated N (Pivot N A d) := by
  intro a ha b hb hab
  cases ha with
  | inl had =>
      cases had
      cases hb with
      | inl hbd => exact False.elim (hab hbd.symm)
      | inr hb => exact hb.2.2
  | inr ha =>
      cases hb with
      | inl hbd =>
          cases hbd
          simpa only [Nat.mul_comm] using ha.2.2
      | inr hb => exact large_product_gt ha.2.1 hb.2.1

/-- A separated family has at most one member at or below the square threshold. -/
theorem small_members_equal {N a b : Nat} {B : Nat → Prop}
    (hsep : Separated N B) (ha : B a) (hb : B b)
    (haSmall : a * a ≤ N) (hbSmall : b * b ≤ N) : a = b := by
  cases Classical.em (a = b) with
  | inl h => exact h
  | inr h =>
      exact False.elim (Nat.not_lt_of_ge (small_product_le haSmall hbSmall)
        (hsep a ha b hb h))

/-- Every separated subfamily lies in one of the canonical repairs:
all large members, or one small pivot with all compatible large members.
No finiteness, coprimality, or reciprocal budget is required. -/
theorem separated_subset_canonical {N : Nat} {A B : Nat → Prop}
    (hBA : Included B A) (hsep : Separated N B) :
    Included B (Large N A) ∨
      ∃ d, A d ∧ d * d ≤ N ∧ Included B (Pivot N A d) := by
  cases Classical.em (∃ d, B d ∧ d * d ≤ N) with
  | inl hs =>
      cases hs with
      | intro d hd =>
          apply Or.inr
          refine ⟨d, hBA d hd.1, hd.2, ?_⟩
          intro b hb
          cases Classical.em (b = d) with
          | inl hbd => exact Or.inl hbd
          | inr hbd =>
              have hprod : N < d * b := hsep d hd.1 b hb
                (fun hdb => hbd hdb.symm)
              have hbLarge : N < b * b :=
                Nat.lt_of_not_ge (fun hbSmall =>
                  Nat.not_lt_of_ge (small_product_le hd.2 hbSmall) hprod)
              exact Or.inr ⟨hBA b hb, hbLarge, hprod⟩
  | inr hs =>
      apply Or.inl
      intro b hb
      exact ⟨hBA b hb, Nat.lt_of_not_ge (fun h => hs ⟨b, hb, h⟩)⟩

end Erdos783.Core

#print axioms Erdos783.Core.small_product_le
#print axioms Erdos783.Core.large_product_gt
#print axioms Erdos783.Core.large_included
#print axioms Erdos783.Core.large_separated
#print axioms Erdos783.Core.pivot_included
#print axioms Erdos783.Core.pivot_separated
#print axioms Erdos783.Core.small_members_equal
#print axioms Erdos783.Core.separated_subset_canonical

