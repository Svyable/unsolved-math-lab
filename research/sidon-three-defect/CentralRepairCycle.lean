import RoleCut

/-! A central-band repair obstruction. Even when the insertion and the parent are both
strictly between the conflicting summands, the ordinary conflict graph need not be bipartite.

The same pattern has a written extension to every cycle length k ≥ 3. Use independent
basis vectors b_i and c_i = b_i - b_(i+1) with indices cyclic. Pair sums are unique:
b+b is immediate, b+c identifies the edge from its negative coordinate except for the
cancellation b_(i+1)+c_i = b_i, and the only linear relation among the c_i is their total
sum, which cannot identify two different pairs. Map b_i to successive positive powers
of 5 with the final power negative. All coefficients in a collision test have magnitude
at most four, so the leading power dominates. The order of the signed values puts zero
strictly between the summands in every listed conflict. This extension is not formalized
here. The next question is whether central odd cycles occupy positive mass in the
near-extremal sets of Erdős #30, not just whether they exist.
-/

set_option autoImplicit false

namespace SidonRoleCut.CentralRepair

def marks : List Int := [-6, -5, -2, 4, 9, 11]
def u : Conflict := ⟨4, -5, 9⟩
def v : Conflict := ⟨9, -2, 11⟩
def w : Conflict := ⟨-2, -6, 4⟩

private theorem central_sidon : Sidon (fun z => z ∈ marks) := by
  have h : ∀ i j k l : Fin marks.length,
      marks.get i + marks.get j = marks.get k + marks.get l →
      (marks.get i = marks.get k ∧ marks.get j = marks.get l) ∨
      (marks.get i = marks.get l ∧ marks.get j = marks.get k) := by decide
  intro a b c d ha hb hc hd he
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hc
  obtain ⟨l, hl⟩ := List.mem_iff_get.mp hd
  rw [← hi, ← hj, ← hk, ← hl] at he ⊢
  exact h i j k l he

private theorem all_conflicts (c : Conflict) (h : c.Valid (fun z => z ∈ marks) 0) :
    c = u ∨ c = v ∨ c = w := by
  have e : ∀ i j k : Fin marks.length,
      marks.get j ≤ marks.get k → 0 + marks.get i = marks.get j + marks.get k →
      (⟨marks.get i, marks.get j, marks.get k⟩ : Conflict) = u ∨
      (⟨marks.get i, marks.get j, marks.get k⟩ : Conflict) = v ∨
      (⟨marks.get i, marks.get j, marks.get k⟩ : Conflict) = w := by decide
  rcases c with ⟨a,b,d⟩
  obtain ⟨ha,hb,hd,ho,he,_,_⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hd
  change marks.get i = a at hi
  change marks.get j = b at hj
  change marks.get k = d at hk
  subst a; subst b; subst d
  exact e i j k ho he

/-- The complete conflict list is a central triangle, with no midpoint or reflection. -/
theorem central_triangle :
    ∀ c, c.Valid (fun z => z ∈ marks) 0 ↔ c = u ∨ c = v ∨ c = w := by
  intro c
  refine ⟨all_conflicts c, ?_⟩
  rintro (rfl | rfl | rfl) <;> simp [Conflict.Valid, marks, u, v, w]

theorem central_triangle_geometry :
    (∀ c : Conflict, c.Valid (fun z => z ∈ marks) 0 →
      c.left < 0 ∧ 0 < c.right ∧ c.left < c.parent ∧ c.parent < c.right) ∧
    u.Child v.parent ∧ v.Child w.parent ∧ w.Child u.parent := by
  constructor
  · intro c h
    rcases all_conflicts c h with (rfl | rfl | rfl) <;> simp [u, v, w]
  · simp [Conflict.Child, u, v, w]

private theorem no_reflection (a b : Int) (ha : a ∈ marks) (hb : b ∈ marks) :
    a + b ≠ 2 * 0 := by
  have h : ∀ i j : Fin marks.length, marks.get i + marks.get j ≠ 2 * 0 := by decide
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  rw [← hi, ← hj]
  exact h i j

/-- One deletion cannot repair this hole; two deletions suffice. -/
theorem central_triangle_exact_repair :
    (∀ D : List Int, Repair (fun z => z ∈ marks) 0 D → 2 ≤ D.length) ∧
    Repair (fun z => z ∈ marks) 0 [4, 9] := by
  have hx : (0 : Int) ∉ marks := by decide
  have hu : u.Valid (fun z => z ∈ marks) 0 := (central_triangle u).2 (Or.inl rfl)
  have hv : v.Valid (fun z => z ∈ marks) 0 := (central_triangle v).2 (Or.inr (Or.inl rfl))
  have hw : w.Valid (fun z => z ∈ marks) 0 := (central_triangle w).2 (Or.inr (Or.inr rfl))
  constructor
  · intro D hD
    have h1 := repair_hits hx hD hu
    have h2 := repair_hits hx hD hv
    have h3 := repair_hits hx hD hw
    cases D with
    | nil =>
      obtain ⟨a, ha, _⟩ := h1
      simp at ha
    | cons a D =>
      cases D with
      | nil =>
        simp [Conflict.Support, Conflict.Child, u] at h1
        simp [Conflict.Support, Conflict.Child, v] at h2
        simp [Conflict.Support, Conflict.Child, w] at h3
        omega
      | cons b D => simp
  · apply (repair_iff central_sidon hx).2
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases all_conflicts c hc with (rfl | rfl | rfl)
      · exact ⟨4, by decide, by simp [Conflict.Support, Conflict.Child, u]⟩
      · exact ⟨9, by decide, by simp [Conflict.Support, Conflict.Child, v]⟩
      · exact ⟨4, by decide, by simp [Conflict.Support, Conflict.Child, w]⟩
    · intro a b ha hb he
      exact False.elim (no_reflection a b ha hb he)

#print axioms central_triangle
#print axioms central_triangle_geometry
#print axioms central_triangle_exact_repair
end SidonRoleCut.CentralRepair
