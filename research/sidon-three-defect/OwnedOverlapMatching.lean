
/-!
Finite ownership matching for the Erdős #30 multiscale ledger.
No asymptotic claim. The overlap enumeration agrees with ForcedWindowFunctional.lean
at 791642a, but this file does not import its admitted SPEC declarations.
-/

namespace OwnedOverlap

def SumUnique (A : List Nat) : Prop :=
  ∀ a b c d : Nat, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def overlapTriples (EL ER B : List Nat) (N : Nat) : List (Nat × Nat × Nat × Nat) :=
  EL.flatMap (fun a => ER.flatMap (fun b => B.flatMap (fun x =>
    (B.filter (fun y => decide (x + a + N = y + b))).map (fun y => (a, b, x, y)))))

theorem mem_overlap {EL ER B : List Nat} {N a b x y : Nat} :
    (a,b,x,y) ∈ overlapTriples EL ER B N ↔
    a ∈ EL ∧ b ∈ ER ∧ x ∈ B ∧ y ∈ B ∧ x + a + N = y + b := by
  simp [overlapTriples, and_assoc, and_left_comm, and_comm]

/-- A genuine Sidon sum uniqueness axiom, restricted to disjoint roles,
    implies ordered difference uniqueness. -/
theorem difference_unique {A : List Nat} (h : SumUnique A)
    {x y u v : Nat} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hxy : x < y) (_huv : u < v) (he : y + u = v + x) :
    x = u ∧ y = v := by
  rcases h y u v x hy hu hv hx he with h₁ | h₂
  · exact ⟨h₁.2.symm, h₁.1⟩
  · omega

/-- Two overlap rows, with explicit ambient membership and separated roles. -/
structure Row (A : List Nat) (N a b x y : Nat) : Prop where
  ha : a ∈ A
  hb : b ∈ A
  hx : x ∈ A
  hy : y ∈ A
  hax : a < x
  hay : a < y
  hxb : x < b
  hyb : y < b
  hbN : b < N
  eqn : x + a + N = y + b

theorem row_order {A : List Nat} {N a b x y : Nat}
    (r : Row A N a b x y) : x < y := by
  have := r.eqn
  have := r.hbN
  omega

/-- A fixed seam label has at most one owner pair. -/
theorem fixed_labels {A : List Nat} {N a b x y u v : Nat} (h : SumUnique A)
    (r : Row A N a b x y) (s : Row A N a b u v) : x = u ∧ y = v := by
  apply difference_unique h r.hx r.hy s.hx s.hy (row_order r) (row_order s)
  have := r.eqn
  have := s.eqn
  omega

/-- An owner pair cannot be attached to two seam labels. -/
theorem fixed_owner {A : List Nat} {N a b c d x y : Nat} (h : SumUnique A)
    (r : Row A N a b x y) (s : Row A N c d x y) : a = c ∧ b = d := by
  have he : a + d = c + b := by have := r.eqn; have := s.eqn; omega
  rcases h a d c b r.ha s.hb s.ha r.hb he with h₁ | h₂
  · exact ⟨h₁.1, h₁.2.symm⟩
  · have := r.hax; have := r.hxb; omega

/-- Fix the left label and either owner vertex: both the other label and
    the other owner vertex are forced. -/
theorem fixed_left_lower {A : List Nat} {N a b d x y v : Nat} (h : SumUnique A)
    (r : Row A N a b x y) (s : Row A N a d x v) : b = d ∧ y = v := by
  have he : y + b = v + d := by have := r.eqn; have := s.eqn; omega
  rcases h y b v d r.hy r.hb s.hy s.hb he with h₁ | h₂
  · exact ⟨h₁.2, h₁.1⟩
  · have := r.hyb; have := s.hyb; omega

theorem fixed_left_upper {A : List Nat} {N a b d x y u : Nat} (h : SumUnique A)
    (r : Row A N a b x y) (s : Row A N a d u y) : b = d ∧ x = u := by
  have he : x + d = u + b := by have := r.eqn; have := s.eqn; omega
  rcases h x d u b r.hx s.hb s.hx r.hb he with h₁ | h₂
  · exact ⟨h₁.2.symm, h₁.1⟩
  · have := r.hxb; omega

/-- The symmetric right-label constraints, in both owner orientations. -/
theorem fixed_right_lower {A : List Nat} {N a b c x y v : Nat} (h : SumUnique A)
    (r : Row A N a b x y) (s : Row A N c b x v) : a = c ∧ y = v := by
  have he : a + v = c + y := by have := r.eqn; have := s.eqn; omega
  rcases h a v c y r.ha s.hy s.ha r.hy he with h₁ | h₂
  · exact ⟨h₁.1, h₁.2.symm⟩
  · have := r.hay; omega

theorem fixed_right_upper {A : List Nat} {N a b c x y u : Nat} (h : SumUnique A)
    (r : Row A N a b x y) (s : Row A N c b u y) : a = c ∧ x = u := by
  have he : x + a = u + c := by have := r.eqn; have := s.eqn; omega
  rcases h x a u c r.hx r.ha s.hx s.ha he with h₁ | h₂
  · exact ⟨h₁.2, h₁.1⟩
  · have := r.hax; have := s.hax; omega

/-- Construct a row directly from the actual overlap list and interval separation. -/
theorem row_of_mem {A EL ER B : List Nat} {N a b x y : Nat}
    (hEL : ∀ z ∈ EL, z ∈ A) (hER : ∀ z ∈ ER, z ∈ A)
    (hB : ∀ z ∈ B, z ∈ A)
    (hLeft : ∀ z ∈ EL, ∀ w ∈ B, z < w)
    (hRight : ∀ z ∈ B, ∀ w ∈ ER, z < w)
    (hN : ∀ z ∈ ER, z < N)
    (hm : (a,b,x,y) ∈ overlapTriples EL ER B N) : Row A N a b x y := by
  obtain ⟨ha,hb,hx,hy,he⟩ := mem_overlap.mp hm
  exact ⟨hEL a ha,hER b hb,hB x hx,hB y hy,
    hLeft a ha x hx,hLeft a ha y hy,hRight x hx b hb,hRight y hy b hb,hN b hb,he⟩

/-- The concrete membership theorem replacing overlap_matching_SPEC.
    No abstract Sidon proposition: the actual sum-uniqueness hypothesis
    and interval separation are explicit. -/
theorem overlap_matching {A EL ER B : List Nat} {N a b x y u v : Nat}
    (hS : SumUnique A)
    (hEL : ∀ z ∈ EL, z ∈ A) (hER : ∀ z ∈ ER, z ∈ A)
    (hB : ∀ z ∈ B, z ∈ A)
    (hLeft : ∀ z ∈ EL, ∀ w ∈ B, z < w)
    (hRight : ∀ z ∈ B, ∀ w ∈ ER, z < w)
    (hN : ∀ z ∈ ER, z < N)
    (hm : (a,b,x,y) ∈ overlapTriples EL ER B N)
    (hn : (a,b,u,v) ∈ overlapTriples EL ER B N) :
    x = u ∧ y = v := by
  exact fixed_labels hS (row_of_mem hEL hER hB hLeft hRight hN hm)
    (row_of_mem hEL hER hB hLeft hRight hN hn)

/-- Packing coordinates determine the whole overlap row, not merely its
    seam distance. This is the injection into the intersection of the
    left and translated-right sumsets. -/
theorem packing_coordinate_unique {A : List Nat}
    {N a b c d x y u v : Nat} (h : SumUnique A)
    (r : Row A N a b x y) (s : Row A N c d u v)
    (he : x + a = u + c) : a = c ∧ b = d ∧ x = u ∧ y = v := by
  have hleft := h x a u c r.hx r.ha s.hx s.ha he
  have hright : y + b = v + d := by
    have := r.eqn
    have := s.eqn
    omega
  have hr := h y b v d r.hy r.hb s.hy s.hb hright
  rcases hleft with hl | hl
  · rcases hr with hr | hr
    · exact ⟨hl.2, hr.2, hl.1, hr.1⟩
    · have := r.hyb
      have := s.hyb
      omega
  · have := r.hax
    have := s.hax
    omega

#print axioms overlap_matching
#print axioms packing_coordinate_unique
#print axioms mem_overlap
#print axioms difference_unique
#print axioms row_order
#print axioms fixed_labels
#print axioms fixed_owner
#print axioms fixed_left_lower
#print axioms fixed_left_upper
#print axioms fixed_right_lower
#print axioms fixed_right_upper
#print axioms row_of_mem

end OwnedOverlap
