import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

set_option warningAsError true

namespace Erdos650Successor

def successors (P : Finset ℤ) (u : ℤ) : Finset ℤ :=
  P.image (fun p => 2 * p - u)

def collisions (P Q : Finset ℤ) (u v : ℤ) : Finset (ℤ × ℤ) :=
  (P ×ˢ Q).filter (fun e => 2 * e.1 - u = 2 * e.2 - v)

private lemma mem_collisions {P Q : Finset ℤ} {u v p q : ℤ} :
    (p, q) ∈ collisions P Q u v ↔
      p ∈ P ∧ q ∈ Q ∧ 2 * p - u = 2 * q - v := by
  simp [collisions, and_assoc]

/-- A collision chain of length two would repeat an original stride.
The two projection images of the collision relation therefore fit disjointly
inside M. No ordering or interval hypotheses are needed for this finite lemma. -/
theorem collision_pairs_card (P Q M : Finset ℤ) (u v : ℤ)
    (hP : P ⊆ M) (hQ : Q ⊆ M)
    (hstride : ∀ p ∈ P, ∀ q ∈ Q, p - u ≠ q - v) :
    2 * (collisions P Q u v).card ≤ M.card := by
  classical
  let E := collisions P Q u v
  let F := E.image Prod.fst
  let S := E.image Prod.snd
  have hleft : Set.InjOn (Prod.fst : ℤ × ℤ → ℤ) (↑E : Set (ℤ × ℤ)) := by
    intro a ha b hb he
    have haeq := (Finset.mem_filter.mp ha).2
    have hbeq := (Finset.mem_filter.mp hb).2
    apply Prod.ext he
    change a.1 = b.1 at he
    change 2 * a.1 - u = 2 * a.2 - v at haeq
    change 2 * b.1 - u = 2 * b.2 - v at hbeq
    omega
  have hright : Set.InjOn (Prod.snd : ℤ × ℤ → ℤ) (↑E : Set (ℤ × ℤ)) := by
    intro a ha b hb he
    have haeq := (Finset.mem_filter.mp ha).2
    have hbeq := (Finset.mem_filter.mp hb).2
    apply Prod.ext ?_ he
    change a.2 = b.2 at he
    change 2 * a.1 - u = 2 * a.2 - v at haeq
    change 2 * b.1 - u = 2 * b.2 - v at hbeq
    omega
  have hF : F.card = E.card := Finset.card_image_of_injOn hleft
  have hS : S.card = E.card := Finset.card_image_of_injOn hright
  have hdisj : Disjoint F S := by
    apply Finset.disjoint_left.mpr
    intro z hzF hzS
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.mp hzF
    obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hzS
    have ha' : a.1 ∈ P ∧ a.2 ∈ Q ∧ 2 * a.1 - u = 2 * a.2 - v :=
      mem_collisions.mp ha
    have hb' : b.1 ∈ P ∧ b.2 ∈ Q ∧ 2 * b.1 - u = 2 * b.2 - v :=
      mem_collisions.mp hb
    have hne := hstride b.1 hb'.1 a.2 ha'.2.1
    change a.1 = z at haz
    change b.2 = z at hbz
    apply hne
    omega
  have hsub : F ∪ S ⊆ M := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact hP (mem_collisions.mp ha).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact hQ (mem_collisions.mp ha).2.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hF, hS] at hcard
  change 2 * E.card ≤ M.card
  omega

/-- Simultaneous control of original differences and doubled successors.
This is an exact integer inequality, with no asymptotic or density premise. -/
theorem successor_union_capacity (P Q M : Finset ℤ) (u v : ℤ)
    (hP : P ⊆ M) (hQ : Q ⊆ M)
    (hstride : ∀ p ∈ P, ∀ q ∈ Q, p - u ≠ q - v) :
    2 * (P.card + Q.card) ≤
      2 * (successors P u ∪ successors Q v).card + M.card := by
  classical
  let E := collisions P Q u v
  have himage :
      E.image (fun e : ℤ × ℤ => 2 * e.1 - u) =
        successors P u ∩ successors Q v := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      have he := mem_collisions.mp ha
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨a.1, he.1, rfl⟩,
         Finset.mem_image.mpr ⟨a.2, he.2.1, he.2.2.symm⟩⟩
    · intro hz
      obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hz
      obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hp
      obtain ⟨q, hq, hqz⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image.mpr
        ⟨(p,q), mem_collisions.mpr ⟨hp,hq,hpz.trans hqz.symm⟩,hpz⟩
  have hinj : Set.InjOn (fun e : ℤ × ℤ => 2 * e.1 - u)
      (↑E : Set (ℤ × ℤ)) := by
    intro a ha b hb he
    have haeq : 2 * a.1 - u = 2 * a.2 - v := (mem_collisions.mp ha).2.2
    have hbeq : 2 * b.1 - u = 2 * b.2 - v := (mem_collisions.mp hb).2.2
    change 2 * a.1 - u = 2 * b.1 - u at he
    have hfirst : a.1 = b.1 := by omega
    apply Prod.ext hfirst
    omega
  have hinter : (successors P u ∩ successors Q v).card = E.card := by
    rw [← himage]
    exact Finset.card_image_of_injOn hinj
  have hPcard : (successors P u).card = P.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ he
    change 2 * a - u = 2 * b - u at he
    omega
  have hQcard : (successors Q v).card = Q.card := by
    apply Finset.card_image_of_injOn
    intro a _ b _ he
    change 2 * a - v = 2 * b - v at he
    omega
  have hunion := Finset.card_union_add_card_inter (successors P u) (successors Q v)
  rw [hinter, hPcard, hQcard] at hunion
  have hbound := collision_pairs_card P Q M u v hP hQ hstride
  change 2 * E.card ≤ M.card at hbound
  omega

/-- The nonboundary two-left profile at eleven has at least eight successors. -/
theorem eleven_two_left_capacity (P Q M : Finset ℤ) (u v : ℤ)
    (hP : P ⊆ M) (hQ : Q ⊆ M)
    (hstride : ∀ p ∈ P, ∀ q ∈ Q, p - u ≠ q - v)
    (hM : M.card ≤ 6) (hcount : 11 ≤ P.card + Q.card) :
    8 ≤ (successors P u ∪ successors Q v).card := by
  have h := successor_union_capacity P Q M u v hP hQ hstride
  omega

/-- At the open right boundary both successor rows exclude the top middle mark:
ten remaining pairs on at most five middle marks still force eight successors. -/
theorem boundary_ten_capacity (P Q M : Finset ℤ) (u v : ℤ)
    (hP : P ⊆ M) (hQ : Q ⊆ M)
    (hstride : ∀ p ∈ P, ∀ q ∈ Q, p - u ≠ q - v)
    (hM : M.card ≤ 5) (hcount : 10 ≤ P.card + Q.card) :
    8 ≤ (successors P u ∪ successors Q v).card := by
  have h := successor_union_capacity P Q M u v hP hQ hstride
  omega

/-- Equality can occur: one collision occupies exactly two middle marks. -/
theorem tight_example :
    2 * (({0} : Finset ℤ).card + ({1} : Finset ℤ).card) =
      2 * (successors {0} 0 ∪ successors {1} 2).card +
        ({0,1} : Finset ℤ).card := by decide

/-- Dropping the original-difference condition admits a two-edge collision chain
and falsifies the claimed capacity inequality. -/
theorem difference_hypothesis_falsifier :
    ¬ (2 * (({0,1} : Finset ℤ).card + ({1,2} : Finset ℤ).card) ≤
      2 * (successors {0,1} 0 ∪ successors {1,2} 2).card +
        ({0,1,2} : Finset ℤ).card) := by decide

#print axioms collision_pairs_card
#print axioms successor_union_capacity
#print axioms eleven_two_left_capacity
#print axioms boundary_ten_capacity
#print axioms tight_example
#print axioms difference_hypothesis_falsifier

end Erdos650Successor
