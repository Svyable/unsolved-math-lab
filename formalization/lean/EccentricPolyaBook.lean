import EccentricPolyaSchedule
import EccentricPolyaMiller
namespace EccentricPolya.Miller
open Window

inductive Tree where
  | empty
  | node (key order value : Nat) (l r : Tree)

def valid : Tree → Bool
  | .empty => true
  | .node p m v l r => decide (0 < v ∧ read p m = v) && valid l && valid r

def get (p : Nat) : Tree → Nat
  | .empty => 0
  | .node j _ v l r => if p = j then v else if p < j then get p l else get p r

theorem getSound {T : Tree} {p : Nat} (h : valid T = true) (nz : 0 < get p T) :
    ∃ m, read p m = get p T := by
  induction T with
  | empty => simp [get] at nz
  | node j m v l r il ir =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [get] at nz ⊢
    split at nz <;> rename_i e <;> simp only [e, ite_true, ite_false]
    · subst j
      exact ⟨m,h.1.1.2⟩
    · split at nz <;> rename_i e <;> simp only [e, ite_true, ite_false]
      · exact il h.1.2 nz
      · exact ir h.2 nz

def strips : List (Nat × Nat × Nat) :=
  [(11,56000,56200), (13,52400,53600), (13,62200,63000),
   (17,70600,71000), (19,66100,66800), (19,73100,73400), (79,83272,83278)]

def strip (k : Nat) (p : Panel) : Bool :=
  strips.any fun (i,l,h) =>
    decide (k = i ∧ p.t = 10^10 ∧ p.u = h*h ∧ p.w+l*l = 10^10)

def panelOK (T : Tree) (k : Nat) (p : Panel) : Bool :=
  decide (p.w = k*1000000 ∧ 0 < get p.u T ∧ k + get p.u T < get p.t T) || strip k p

def booked (T : Tree) : Nat → List (List Panel) → Bool
  | _, [] => true
  | k, xs::xss => xs.all (panelOK T k) && booked T (k+1) xss

theorem bookedRow {T : Tree} {m k : Nat} {xss : List (List Panel)} {xs : List Panel}
    (audit : booked T m xss = true) (lo : m ≤ k) (row : xss[k-m]? = some xs) :
    ∀ p ∈ xs, panelOK T k p = true := by
  induction xss generalizing m with
  | nil => simp at row
  | cons ys yss ih =>
    simp only [booked, Bool.and_eq_true] at audit
    by_cases h : k = m
    · subst k
      simp at row
      subst xs
      exact List.all_eq_true.mp audit.1
    · rw [show k-m = k-(m+1)+1 by omega, List.getElem?_cons_succ] at row
      exact ih audit.2 (by omega) row

theorem discharge {T : Tree} {F : Nat → Nat} {k : Nat} {p : Panel}
    (validT : valid T = true)
    (sound : ∀ j m, 0 < read j m → F j = read j m)
    (ok : panelOK T k p = true) :
    (p.w = k*1000000 ∧ k+F p.u < F p.t) ∨ strip k p = true := by
  simp only [panelOK, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨hw,hu,ht⟩ | h
  · obtain ⟨i,hi⟩ := getSound validT hu
    obtain ⟨j,hj⟩ := getSound validT (show 0 < get p.t T by omega)
    have u := sound p.u i (by omega)
    have t := sound p.t j (by omega)
    exact Or.inl ⟨hw,by omega⟩
  · exact Or.inr h

end EccentricPolya.Miller
