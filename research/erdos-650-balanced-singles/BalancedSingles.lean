import Init

/-! A genuine arithmetic counterexample to a nine-single-row ceiling.
All statements concern the displayed endpoint, including the entire
open interval. This is not a Hall-deficient family. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Erdos650BalancedSingles

def order : Nat := 258
def start : Nat := 213791802952164976868
def width : Nat := 3 * order

structure Row where
  left : Nat
  middle : Nat
  right : Nat
  stride : Nat
  deriving DecidableEq, Repr

def rows : List Row := [
  ⟨157,382,607,225⟩, ⟨157,386,615,229⟩,
  ⟨169,382,595,213⟩, ⟨169,388,607,219⟩,
  ⟨169,392,615,223⟩, ⟨177,382,587,205⟩,
  ⟨177,386,595,209⟩, ⟨177,392,607,215⟩,
  ⟨189,388,587,199⟩, ⟨189,392,595,203⟩]

def leftMarks : List Nat := [157,169,177,189]
def middleMarks : List Nat := [382,386,388,392]
def rightMarks : List Nat := [587,595,607,615]
def marks : List Nat := leftMarks ++ middleMarks ++ rightMarks
def strides : List Nat := rows.map Row.stride

/-- Local offsets of all available multiples in the open interval. -/
def hits (a : Nat) : List Nat :=
  (List.range width).filter (fun t => decide (0 < t) && (start+t) % a == 0)

/-- Each row has precisely these three multiples in the entire open
interval; the quantifier over t is not truncated to the twelve marks. -/
theorem exact_row (r : Row) (hr : r ∈ rows) (t : Nat) :
    (0 < t ∧ t < width ∧ r.stride ∣ start+t) ↔
      t = r.left ∨ t = r.middle ∨ t = r.right := by
  simp only [rows, List.mem_cons, List.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [width, order, start, Nat.dvd_iff_mod_eq_zero]
  all_goals omega

/-- Ten distinct legal strides, and one hit in each third for each. -/
theorem row_geometry :
    rows.length = 10 ∧ strides.Nodup ∧
    (∀ r ∈ rows,
      0 < r.stride ∧ r.stride ≤ order ∧
      r.left ∈ leftMarks ∧ r.middle ∈ middleMarks ∧ r.right ∈ rightMarks ∧
      0 < r.left ∧ r.left ≤ order ∧
      order < r.middle ∧ r.middle ≤ 2*order ∧
      2*order < r.right ∧ r.right < width ∧
      r.middle = r.left+r.stride ∧ r.right = r.middle+r.stride) := by
  decide

/-- The middle hit is below the midpoint in five rows and above it
in five rows. None lies on the midpoint. -/
theorem balanced_five_five :
    (rows.filter (fun r => decide (2*r.middle ≤ 3*order))).length = 5 ∧
    (rows.filter (fun r => decide (3*order < 2*r.middle))).length = 5 := by
  decide

/-- Exactly twelve distinct neighbors, four in each third. -/
theorem four_four_four :
    marks.Nodup ∧ marks.length = 12 ∧
    leftMarks.length = 4 ∧ middleMarks.length = 4 ∧ rightMarks.length = 4 := by
  decide

def actualNeighborhood : List Nat :=
  (List.range width).filter (fun t =>
    decide (0 < t) && rows.any (fun r => (start+t) % r.stride == 0))

/-- The union is computed using actual multiples at the actual start. -/
theorem exact_neighborhood : actualNeighborhood = marks := by
  decide

/-- The explicit configuration violates a ceiling of nine single rows. -/
theorem exceeds_nine : ¬ rows.length ≤ 9 := by decide

/-- A necessary first-hit test. The universal theorem below proves
that no genuine additional stride can evade this finite filter. -/
def candidateStrides : List Nat :=
  (List.range (order+1)).filter (fun a =>
    decide (0 < a) && marks.contains (a-start%a))

theorem candidates_exact :
    candidateStrides = [199,203,205,209,213,215,219,223,225,229] := by
  decide

/-- No further stride can be added without creating a new neighbor.
The local-subset assumption ranges over the entire open interval. -/
theorem no_additional_stride (a : Nat) (ha : 0 < a) (hbound : a ≤ order)
    (hlocal : ∀ t : Nat, 0 < t → t < width → a ∣ start+t → t ∈ marks) :
    a ∈ strides := by
  have hrem : start%a < a := Nat.mod_lt start ha
  have htpos : 0 < a-start%a := by omega
  have htwidth : a-start%a < width := by
    simp only [width, order] at *
    omega
  have hdiv : a ∣ start+(a-start%a) := by
    refine ⟨start/a+1, ?_⟩
    have hid := Nat.mod_add_div start a
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hmark := hlocal (a-start%a) htpos htwidth hdiv
  have hc : a ∈ candidateStrides := by
    simp only [candidateStrides, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    exact ⟨by omega, ha, hmark⟩
  rw [candidates_exact] at hc
  simp only [List.mem_cons, List.mem_singleton] at hc
  simp only [strides, rows, List.map_cons, List.map_nil,
    List.mem_cons, List.mem_singleton]
  omega

def period : Nat := 886444980314005156275

theorem period_strides : ∀ r ∈ rows, r.stride ∣ period := by decide

/-- The same exact three-hit pattern recurs at an unbounded arithmetic
progression of starts; every translate uses the same twelve offsets. -/
theorem translated_exact_row (r : Row) (hr : r ∈ rows) (s t : Nat) :
    (0 < t ∧ t < width ∧ r.stride ∣ start+s*period+t) ↔
      t = r.left ∨ t = r.middle ∨ t = r.right := by
  have hp := period_strides r hr
  have he : start+s*period+t = (start+t)+s*period := by omega
  have hm : (start+s*period+t)%r.stride = (start+t)%r.stride := by
    rw [he, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hp]
    simp only [Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  simpa only [Nat.dvd_iff_mod_eq_zero, hm] using exact_row r hr t

def matching : List (Nat × Nat) := [
  (225,382), (229,157), (213,169), (219,388), (223,615),
  (205,587), (209,386), (215,392), (199,189), (203,595)]

/-- An explicit system of distinct representatives. In particular the
displayed family is not a counterexample to the Hall conclusion. -/
theorem positive_matching :
    matching.map Prod.fst = strides ∧ (matching.map Prod.snd).Nodup ∧
    (∀ p ∈ matching, 0 < p.2 ∧ p.2 < width ∧ p.1 ∣ start+p.2) := by
  decide

#print axioms exact_row
#print axioms row_geometry
#print axioms balanced_five_five
#print axioms four_four_four
#print axioms exact_neighborhood
#print axioms exceeds_nine
#print axioms candidates_exact
#print axioms no_additional_stride
#print axioms period_strides
#print axioms translated_exact_row
#print axioms positive_matching

end Erdos650BalancedSingles
