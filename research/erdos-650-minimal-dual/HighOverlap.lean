import MinimalDual

set_option warningAsError true

/-! The upper-stride double-overlap graph of actual open 3N windows.
Every exceptional pair is a 4:3 pair, and the exceptional graph is a matching. -/

namespace Erdos650.HighOverlap
open Erdos650.MinimalDual

def High (N a : Nat) : Prop := 2*N < 3*a ∧ a ≤ N

def DoubleOverlap (k N a b : Nat) : Prop :=
  a ≠ b ∧ ∃ x y : Nat, x < y ∧
    x ∈ marks k N a ∧ y ∈ marks k N a ∧
    x ∈ marks k N b ∧ y ∈ marks k N b

/-- No relaxed support pattern: two common marks have a common positive
multiple as their gap. The upper-band bounds force quotient pair (4,3). -/
theorem high_common_gap {N a b d : Nat}
    (ha : High N a) (hb : High N b) (hab : a < b)
    (hd : 0 < d) (hupper : d < 3*N) (hda : a ∣ d) (hdb : b ∣ d) :
    d = 4*a ∧ 4*a = 3*b := by
  obtain ⟨haL,haU⟩ := ha
  obtain ⟨hbL,hbU⟩ := hb
  obtain ⟨i,hi⟩ := hda
  obtain ⟨j,hj⟩ := hdb
  have hi0 : 0 < i := by
    by_contra! h
    have hz : i=0 := by omega
    simp [hz] at hi
    omega
  have hj0 : 0 < j := by
    by_contra! h
    have hz : j=0 := by omega
    simp [hz] at hj
    omega
  have hi4 : i ≤ 4 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left a (show 5 ≤ i by omega)
    omega
  have hj4 : j ≤ 4 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left b (show 5 ≤ j by omega)
    omega
  have hic : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  have hjc : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases hic with rfl|rfl|rfl|rfl <;>
    rcases hjc with rfl|rfl|rfl|rfl <;> constructor <;> omega

theorem actual_common_gap {k N a b x y : Nat}
    (ha : High N a) (hb : High N b) (hab : a < b) (hxy : x < y)
    (hxa : x ∈ marks k N a) (hya : y ∈ marks k N a)
    (hxb : x ∈ marks k N b) (hyb : y ∈ marks k N b) :
    y-x = 4*a ∧ 4*a = 3*b := by
  obtain ⟨hxL,_,hxd⟩ := mem_marks.mp hxa
  obtain ⟨_,hyU,hyd⟩ := mem_marks.mp hya
  exact high_common_gap ha hb hab (by omega) (by omega)
    (Nat.dvd_sub hyd hxd) (Nat.dvd_sub (mem_marks.mp hyb).2.2 (mem_marks.mp hxb).2.2)

theorem doubleOverlap_ratio {k N a b : Nat}
    (ha : High N a) (hb : High N b) (h : DoubleOverlap k N a b) :
    4*a=3*b ∨ 4*b=3*a := by
  obtain ⟨hne,x,y,hxy,hxa,hya,hxb,hyb⟩ := h
  by_cases hab : a < b
  · exact Or.inl (actual_common_gap ha hb hab hxy hxa hya hxb hyb).2
  · exact Or.inr (actual_common_gap hb ha (by omega) hxy hxb hyb hxa hya).2

/-- The exceptional overlap graph has degree at most one. In particular
its edges cannot form chains or cycles at this scale. -/
theorem doubleOverlap_matching {k N a b c : Nat}
    (ha : High N a) (hb : High N b) (hc : High N c)
    (hab : DoubleOverlap k N a b) (hac : DoubleOverlap k N a c) :
    b=c := by
  obtain ⟨haL,haU⟩ := ha
  obtain ⟨hbL,hbU⟩ := hb
  obtain ⟨hcL,hcU⟩ := hc
  have h1 := doubleOverlap_ratio (show High N a from ⟨haL,haU⟩)
    (show High N b from ⟨hbL,hbU⟩) hab
  have h2 := doubleOverlap_ratio (show High N a from ⟨haL,haU⟩)
    (show High N c from ⟨hcL,hcU⟩) hac
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega

/-- Both shared marks must lie in the outermost thirds of a length-N
third: x<k+N/3 and y>k+8N/3, stated without fractions. -/
theorem double_common_extremes {k N a b x y : Nat}
    (ha : High N a) (hb : High N b) (hne : a ≠ b) (hxy : x < y)
    (hxa : x ∈ marks k N a) (hya : y ∈ marks k N a)
    (hxb : x ∈ marks k N b) (hyb : y ∈ marks k N b) :
    3*x < 3*k+N ∧ 3*k+8*N < 3*y := by
  have hx := (mem_marks.mp hxa).1
  have hy := (mem_marks.mp hya).2.1
  have haL := ha.1
  have hbL := hb.1
  by_cases hab : a < b
  · have hg := (actual_common_gap ha hb hab hxy hxa hya hxb hyb).1
    omega
  · have hg := (actual_common_gap hb ha (by omega) hxy hxb hyb hxa hya).1
    omega

theorem no_three_common {k N a b x y z : Nat}
    (ha : High N a) (hb : High N b) (hne : a ≠ b)
    (hxy : x < y) (hyz : y < z)
    (hxa : x ∈ marks k N a) (hya : y ∈ marks k N a) (hza : z ∈ marks k N a)
    (hxb : x ∈ marks k N b) (hyb : y ∈ marks k N b) (hzb : z ∈ marks k N b) :
    False := by
  have h1 := double_common_extremes ha hb hne hxy hxa hya hxb hyb
  have h2 := double_common_extremes ha hb hne hyz hya hza hyb hzb
  omega

/-- In the central closed strip any two distinct supporting high strides
share precisely that mark: no other common point is possible. -/
theorem central_common_unique {k N a b x y : Nat}
    (ha : High N a) (hb : High N b) (hne : a ≠ b)
    (hcentral : 3*k+N ≤ 3*x ∧ 3*x ≤ 3*k+8*N)
    (hxa : x ∈ marks k N a) (hya : y ∈ marks k N a)
    (hxb : x ∈ marks k N b) (hyb : y ∈ marks k N b) :
    x=y := by
  rcases Nat.lt_trichotomy x y with h|h|h
  · have he := double_common_extremes ha hb hne h hxa hya hxb hyb
    omega
  · exact h
  · have he := double_common_extremes ha hb hne h hya hxa hyb hxb
    omega

/-- Actual minimal Hall circuit interface: every central mark has two
supporting strides whose entire intersection is a singleton. -/
theorem circuit_central_pair {k N : Nat} {A : Finset Nat}
    (h : Circuit (marks k N) A) (hhigh : ∀ a ∈ A, High N a)
    {x : Nat} (hx : x ∈ Nbr (marks k N) A)
    (hcentral : 3*k+N ≤ 3*x ∧ 3*x ≤ 3*k+8*N) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      x ∈ marks k N a ∧ x ∈ marks k N b ∧
      ∀ y, y ∈ marks k N a → y ∈ marks k N b → y=x := by
  obtain ⟨a,ha,b,hb,hne,hxa,hxb⟩ := two_supports h hx
  refine ⟨a,ha,b,hb,hne,hxa,hxb,?_⟩
  intro y hya hyb
  exact (central_common_unique (hhigh a ha) (hhigh b hb) hne
    hcentral hxa hya hxb hyb).symm

theorem genuine_edge :
    High 13 9 ∧ High 13 12 ∧ DoubleOverlap 35 13 9 12 := by
  refine ⟨by decide,by decide,by decide,36,72,by decide,?_,?_,?_,?_⟩ <;> decide

/-- Dropping the strict upper-band cutoff really permits a different
ratio, even with actual open interval marks. -/
theorem threshold_falsifier :
    3*8=2*12 ∧ DoubleOverlap 23 12 8 12 ∧ 4*8 ≠ 3*12 := by
  refine ⟨by decide,⟨by decide,24,48,by decide,?_,?_,?_,?_⟩,by decide⟩ <;> decide

/-- In the broader half-band, the actual exceptional graph can fork. -/
theorem half_band_fork :
    DoubleOverlap 23 11 6 8 ∧ DoubleOverlap 23 11 6 9 ∧ (8:Nat) ≠ 9 := by
  refine ⟨⟨by decide,24,48,by decide,?_,?_,?_,?_⟩,
    ⟨by decide,36,54,by decide,?_,?_,?_,?_⟩,by decide⟩ <;> decide

#print axioms high_common_gap
#print axioms actual_common_gap
#print axioms doubleOverlap_ratio
#print axioms doubleOverlap_matching
#print axioms double_common_extremes
#print axioms no_three_common
#print axioms central_common_unique
#print axioms circuit_central_pair
#print axioms genuine_edge
#print axioms threshold_falsifier
#print axioms half_band_fork
end Erdos650.HighOverlap
