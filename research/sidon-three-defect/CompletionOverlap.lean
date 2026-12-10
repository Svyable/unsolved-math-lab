module

public import Lean

@[expose] public section

/-! A shared-difference obstruction and a three-role bound for Sidon completion. -/

namespace SidonCompletion

/-- The endpoint and middle sets have no common nonzero signed difference. -/
def DiffSeparated (E M : Int → Prop) : Prop :=
  ∀ e e' m m' : Int, E e → E e' → M m → M m' →
    e - e' = m - m' → e = e'

/-- Absence of a shared difference is exactly injectivity of the cross sums. -/
theorem diffSeparated_iff_crossSum_unique (E M : Int → Prop) :
    DiffSeparated E M ↔
      ∀ e e' m m' : Int, E e → E e' → M m → M m' →
        e + m = e' + m' → e = e' ∧ m = m' := by
  constructor
  · intro h e e' m m' he he' hm hm' hs
    have hd : e - e' = m' - m := by omega
    have heq := h e e' m' m he he' hm' hm hd
    exact ⟨heq, by omega⟩
  · intro h e e' m m' he he' hm hm' hd
    have hs : e + m' = e' + m := by omega
    exact (h e e' m' m he he' hm' hm hs).1

/-- The three roles of two marked middle points in a three-point mixed conflict. -/
inductive Role where
  | bothSummands
  | firstSummand
  | secondSummand
  deriving DecidableEq

/-- For marked x,y and third middle point z, the endpoint that creates a collision. -/
def endpoint (role : Role) (x y z : Int) : Int :=
  match role with
  | .bothSummands => x + y - z
  | .firstSummand => x + z - y
  | .secondSummand => y + z - x

/-- Under cross-sum injectivity, a marked pair has at most one completion per role. -/
theorem third_point_unique_per_role {E M : Int → Prop} (h : DiffSeparated E M)
    (role : Role) (x y z z' : Int)
    (hz : M z) (hz' : M z')
    (he : E (endpoint role x y z)) (he' : E (endpoint role x y z')) :
    z = z' := by
  cases role with
  | bothSummands =>
    simp only [endpoint] at he he'
    have hd : (x + y - z) - (x + y - z') = z' - z := by omega
    have heq := h _ _ _ _ he he' hz' hz hd
    omega
  | firstSummand =>
    simp only [endpoint] at he he'
    have hd : (x + z - y) - (x + z' - y) = z - z' := by omega
    have heq := h _ _ _ _ he he' hz hz' hd
    omega
  | secondSummand =>
    simp only [endpoint] at he he'
    have hd : (y + z - x) - (y + z' - x) = z - z' := by omega
    have heq := h _ _ _ _ he he' hz hz' hd
    omega

/-- The role map is injective: the marked pair admits at most three
(role, third-point) completions across all allowed endpoints. -/
theorem role_injective {E M : Int → Prop} (h : DiffSeparated E M) (x y : Int) :
    Function.Injective
      (fun a : {a : Role × Int // M a.2 ∧ E (endpoint a.1 x y a.2)} =>
        a.val.1) := by
  intro a b hr
  change a.val.1 = b.val.1 at hr
  apply Subtype.ext
  apply Prod.ext hr
  have he' : E (endpoint a.val.1 x y b.val.2) := by
    rw [hr]
    exact b.property.2
  exact third_point_unique_per_role h a.val.1 x y a.val.2 b.val.2
    a.property.1 b.property.1 a.property.2 he'

/-- Four completions cannot be pairwise distinct. -/
theorem at_most_three {E M : Int → Prop} (h : DiffSeparated E M) (x y : Int)
    (a b c d : {a : Role × Int // M a.2 ∧ E (endpoint a.1 x y a.2)}) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  let f := role_injective h x y
  have hr : a.val.1 = b.val.1 ∨ a.val.1 = c.val.1 ∨ a.val.1 = d.val.1 ∨
      b.val.1 = c.val.1 ∨ b.val.1 = d.val.1 ∨ c.val.1 = d.val.1 := by
    cases a.val.1 <;> cases b.val.1 <;> cases c.val.1 <;> cases d.val.1 <;> decide
  rcases hr with h' | h' | h' | h' | h' | h'
  · exact Or.inl (f h')
  · exact Or.inr (Or.inl (f h'))
  · exact Or.inr (Or.inr (Or.inl (f h')))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (f h'))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (f h')))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (f h')))))

def exampleEnd (e : Int) := e = -2 ∨ e = -8 ∨ e = 13
def exampleMiddle (m : Int) := m = 0 ∨ m = 9 ∨ m = 11 ∨ m = 1 ∨ m = 4

/-- The three-role bound is attained, even with all endpoints outside the middle span. -/
theorem sharp_example :
    DiffSeparated exampleEnd exampleMiddle ∧
    (∀ m, exampleMiddle m → 0 ≤ m ∧ m ≤ 11) ∧
    (∀ e, exampleEnd e → e < 0 ∨ 11 < e) ∧
    (exampleMiddle 0 ∧ exampleMiddle 9) ∧
    (exampleMiddle 11 ∧ exampleEnd (endpoint .bothSummands 0 9 11)) ∧
    (exampleMiddle 1 ∧ exampleEnd (endpoint .firstSummand 0 9 1)) ∧
    (exampleMiddle 4 ∧ exampleEnd (endpoint .secondSummand 0 9 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e e' m m' he he' hm hm' hd
    unfold exampleEnd at he he'
    unfold exampleMiddle at hm hm'
    omega
  · intro m hm
    unfold exampleMiddle at hm
    omega
  · intro e he
    unfold exampleEnd at he
    omega
  all_goals
    simp [exampleMiddle, exampleEnd, endpoint]

end SidonCompletion

#print axioms SidonCompletion.diffSeparated_iff_crossSum_unique
#print axioms SidonCompletion.third_point_unique_per_role
#print axioms SidonCompletion.role_injective
#print axioms SidonCompletion.at_most_three
#print axioms SidonCompletion.sharp_example
