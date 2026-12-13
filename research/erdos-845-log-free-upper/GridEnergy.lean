import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Grid

def total : List Int → Int
  | [] => 0
  | a::xs => a + total xs

def squares : List Int → Int
  | [] => 0
  | a::xs => a*a + squares xs

def diffSquares (a : Int) : List Int → Int
  | [] => 0
  | b::xs => (a-b)*(a-b) + diffSquares a xs

def pairEnergy : List Int → Int
  | [] => 0
  | a::xs => diffSquares a xs + pairEnergy xs

def jumpFrom (a : Int) : List Int → Int
  | [] => 0
  | b::xs => (a-b)*(a-b) + jumpFrom b xs

def jumpEnergy : List Int → Int
  | [] => 0
  | a::xs => jumpFrom a xs

def DownFrom (a : Int) : List Int → Prop
  | [] => True
  | b::xs => b ≤ a ∧ DownFrom b xs

def Down : List Int → Prop
  | [] => True
  | a::xs => DownFrom a xs

def blockLoss (xs : List Int) : Int :=
  (xs.length : Int)*squares xs - total xs*total xs

theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem diffSquares_nonneg (a : Int) (xs : List Int) :
    0 ≤ diffSquares a xs := by
  induction xs with
  | nil => simp [diffSquares]
  | cons b xs ih =>
    have h := sq_nonneg (a-b)
    change 0 ≤ (a-b)*(a-b)+diffSquares a xs
    omega

theorem pairEnergy_nonneg (xs : List Int) : 0 ≤ pairEnergy xs := by
  induction xs with
  | nil => simp [pairEnergy]
  | cons a xs ih =>
    have h := diffSquares_nonneg a xs
    change 0 ≤ diffSquares a xs + pairEnergy xs
    omega

theorem diffSquares_formula (a : Int) (xs : List Int) :
    diffSquares a xs = (xs.length : Int)*a*a-2*a*total xs+squares xs := by
  induction xs with
  | nil => simp [diffSquares, total, squares]
  | cons b xs ih =>
    change (a-b)*(a-b) + diffSquares a xs =
      ((xs.length : Int)+1)*a*a-2*a*(b+total xs)+(b*b+squares xs)
    rw [ih]
    grind only

/-- Exact finite variance identity, without a division or an integral. -/
theorem pairEnergy_eq (xs : List Int) : pairEnergy xs = blockLoss xs := by
  induction xs with
  | nil => simp [pairEnergy, blockLoss, total, squares]
  | cons a xs ih =>
    change diffSquares a xs + pairEnergy xs =
      ((xs.length : Int)+1)*(a*a+squares xs) -
        (a+total xs)*(a+total xs)
    rw [diffSquares_formula, ih]
    unfold blockLoss
    grind only

theorem diffSquares_snoc (a : Int) (xs : List Int) (b : Int) :
    diffSquares a (xs++[b]) = diffSquares a xs+(a-b)*(a-b) := by
  induction xs with
  | nil => simp [diffSquares]
  | cons c xs ih =>
    change (a-c)*(a-c)+diffSquares a (xs++[b]) =
      (a-c)*(a-c)+diffSquares a xs+(a-b)*(a-b)
    omega

theorem pairEnergy_snoc (xs : List Int) (b : Int) :
    pairEnergy (xs++[b]) = pairEnergy xs+diffSquares b xs := by
  induction xs with
  | nil => simp [pairEnergy, diffSquares]
  | cons a xs ih =>
    change diffSquares a (xs++[b])+pairEnergy (xs++[b]) =
      diffSquares a xs+pairEnergy xs+((b-a)*(b-a)+diffSquares b xs)
    rw [diffSquares_snoc, ih]
    have he : (a-b)*(a-b)=(b-a)*(b-a) := by grind only
    omega

/-- The two endpoint-to-interior squared distances pay for one half of
the endpoint range squared, independently of the interior value. -/
theorem endpoint_pairs (a b : Int) (xs : List Int) :
    (xs.length : Int)*((a-b)*(a-b)) ≤
      2*(diffSquares a xs+diffSquares b xs) := by
  induction xs with
  | nil => simp [diffSquares]
  | cons x xs ih =>
    have h := sq_nonneg (a+b-2*x)
    have he : 2*((a-x)*(a-x)+(b-x)*(b-x)) =
        (a-b)*(a-b)+(a+b-2*x)*(a+b-2*x) := by grind only
    change ((xs.length : Int)+1)*((a-b)*(a-b)) ≤
      2*((a-x)*(a-x)+diffSquares a xs+((b-x)*(b-x)+diffSquares b xs))
    rw [Int.add_mul, Int.one_mul]
    omega

theorem endpoint_energy (a b : Int) (xs : List Int) :
    ((xs.length : Int)+2)*((a-b)*(a-b)) ≤
      2*pairEnergy (a::(xs++[b])) := by
  have hp := endpoint_pairs a b xs
  have hn := pairEnergy_nonneg xs
  change ((xs.length : Int)+2)*((a-b)*(a-b)) ≤
    2*(diffSquares a (xs++[b])+pairEnergy (xs++[b]))
  rw [diffSquares_snoc, pairEnergy_snoc, Int.add_mul]
  omega

theorem down_end (a b : Int) (xs : List Int)
    (h : DownFrom a (xs++[b])) : b ≤ a := by
  induction xs generalizing a with
  | nil => exact h.1
  | cons x xs ih =>
    exact Int.le_trans (ih x h.2) h.1

/-- Monotone jumps have sum of squares at most the square of their total range. -/
theorem jump_range (a b : Int) (xs : List Int)
    (h : DownFrom a (xs++[b])) :
    jumpFrom a (xs++[b]) ≤ (a-b)*(a-b) := by
  induction xs generalizing a with
  | nil => simp [jumpFrom]
  | cons x xs ih =>
    have hxa : x ≤ a := h.1
    have hbx := down_end x b xs h.2
    have hj := ih x h.2
    have hc := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ x-b by omega)
    have he : (a-b)*(a-b) =
        (a-x)*(a-x)+(x-b)*(x-b)+2*((a-x)*(x-b)) := by grind only
    change (a-x)*(a-x)+jumpFrom x (xs++[b]) ≤ (a-b)*(a-b)
    omega

theorem snoc_nonempty (xs : List Int) (h : xs ≠ []) :
    ∃ ys : List Int, ∃ b : Int, xs = ys++[b] := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons a xs ih =>
    by_cases hx : xs = []
    · subst xs
      exact ⟨[],a,rfl⟩
    · obtain ⟨ys,b,he⟩ := ih hx
      exact ⟨a::ys,b,congrArg (List.cons a) he⟩

/-- The finite local energy inequality for any descending block.
It is exactly twice the normalized variance loss, with denominators cleared. -/
theorem block_energy_loss (xs : List Int) (h : Down xs) :
    (xs.length : Int)*jumpEnergy xs ≤ 2*blockLoss xs := by
  rw [← pairEnergy_eq]
  cases xs with
  | nil => simp [jumpEnergy, pairEnergy]
  | cons a xs =>
    by_cases hx : xs = []
    · subst xs
      simp [jumpEnergy, jumpFrom, pairEnergy, diffSquares]
    · obtain ⟨ys,b,he⟩ := snoc_nonempty xs hx
      subst xs
      have hd : DownFrom a (ys++[b]) := h
      have hj := jump_range a b ys hd
      have hp := endpoint_energy a b ys
      have hl : ((a::(ys++[b])).length : Int) = (ys.length : Int)+2 := by
        simp only [List.length_cons, List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one]
        omega
      have hn : 0 ≤ (ys.length : Int)+2 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hj hn
      change ((a::(ys++[b])).length : Int)*jumpFrom a (ys++[b]) ≤
        2*pairEnergy (a::(ys++[b]))
      rw [hl]
      exact Int.le_trans hm hp

theorem total_ge (xs : List Int) (a : Int)
    (h : ∀ x ∈ xs, a ≤ x) : (xs.length : Int)*a ≤ total xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change ((xs.length : Int)+1)*a ≤ x+total xs
    rw [Int.add_mul, Int.one_mul]
    omega

theorem total_le (xs : List Int) (a : Int)
    (h : ∀ x ∈ xs, x ≤ a) : total xs ≤ (xs.length : Int)*a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change x+total xs ≤ ((xs.length : Int)+1)*a
    rw [Int.add_mul, Int.one_mul]
    omega

theorem down_upper (a : Int) (xs : List Int) (h : DownFrom a xs) :
    ∀ x ∈ xs, x ≤ a := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · rw [he]; exact h.1
    · exact Int.le_trans (ih b h.2 x he) h.1

theorem down_lower (a b : Int) (xs : List Int)
    (h : DownFrom a (xs++[b])) :
    ∀ x ∈ a::(xs++[b]), b ≤ x := by
  induction xs generalizing a with
  | nil =>
    have hb : b ≤ a := h.1
    intro x hx
    simp at hx
    rcases hx with he|he <;> omega
  | cons c xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · have hb := down_end c b xs h.2
      have hc : c ≤ a := h.1
      omega
    · exact ih c h.2 x he

/-- A boundary at a block edge cannot lose its height difference after averaging.
The new integer heights are block sums; the common height denominator is multiplied by m. -/
theorem boundary_persistence (m : Nat) (left right : List Int) (a b : Int)
    (hl : left.length = m) (hr : right.length = m)
    (ha : ∀ x ∈ left, a ≤ x) (hb : ∀ x ∈ right, x ≤ b) :
    (m : Int)*(a-b) ≤ total left-total right := by
  have h1 := total_ge left a ha
  have h2 := total_le right b hb
  rw [hl] at h1
  rw [hr] at h2
  rw [Int.mul_sub]
  omega

theorem actual_boundary_persistence (m : Nat) (leftPrefix rightTail : List Int) (a b : Int)
    (hl : (leftPrefix++[a]).length=m) (hr : (b::rightTail).length=m)
    (hdl : Down (leftPrefix++[a])) (hdr : Down (b::rightTail)) :
    (m : Int)*(a-b) ≤ total (leftPrefix++[a])-total (b::rightTail) := by
  apply boundary_persistence m _ _ a b hl hr
  · cases leftPrefix with
    | nil => simp
    | cons c xs =>
      exact down_lower c a xs hdl
  · intro x hx
    rcases List.mem_cons.mp hx with he|he
    · simp [he]
    · exact down_upper b rightTail hdr x he

def blockJumps : List (List Int) → Int
  | [] => 0
  | xs::bs => jumpEnergy xs+blockJumps bs

def blockLosses : List (List Int) → Int
  | [] => 0
  | xs::bs => blockLoss xs+blockLosses bs

/-- Integer numerators of the new heights after group-and-duplicate. -/
def groupDuplicate : List (List Int) → List Int
  | [] => []
  | xs::bs => total xs::total xs::groupDuplicate bs

theorem squares_append (xs ys : List Int) :
    squares (xs++ys) = squares xs+squares ys := by
  induction xs with
  | nil => simp [squares]
  | cons a xs ih =>
    change a*a+squares (xs++ys) = a*a+squares xs+squares ys
    omega

theorem aggregate_energy (m : Nat) (bs : List (List Int))
    (h : ∀ xs ∈ bs, xs.length=m ∧ Down xs) :
    (m : Int)*blockJumps bs ≤ 2*blockLosses bs := by
  induction bs with
  | nil => simp [blockJumps, blockLosses]
  | cons xs bs ih =>
    have hs := h xs (by simp)
    have hb := block_energy_loss xs hs.2
    rw [hs.1] at hb
    have ht := ih (fun ys hy => h ys (by simp [hy]))
    change (m : Int)*(jumpEnergy xs+blockJumps bs) ≤
      2*(blockLoss xs+blockLosses bs)
    rw [Int.mul_add, Int.mul_add]
    omega

/-- Exact energy numerator before and after the concrete group-and-duplicate map. -/
theorem group_energy_identity (m : Nat) (bs : List (List Int))
    (h : ∀ xs ∈ bs, xs.length=m) :
    2*blockLosses bs = 2*(m : Int)*squares bs.flatten-squares (groupDuplicate bs) := by
  induction bs with
  | nil => simp [blockLosses, squares, groupDuplicate]
  | cons xs bs ih =>
    have hl := h xs (by simp)
    have ht := ih (fun ys hy => h ys (by simp [hy]))
    change 2*(blockLoss xs+blockLosses bs) =
      2*(m : Int)*squares (xs++bs.flatten) -
        (total xs*total xs+(total xs*total xs+squares (groupDuplicate bs)))
    rw [squares_append]
    unfold blockLoss
    rw [hl]
    simp only [Int.mul_add]
    omega

/-- Actual scaled grid loss pays for all internal jumps of all monotone blocks. -/
theorem grid_energy_loss (m : Nat) (bs : List (List Int))
    (h : ∀ xs ∈ bs, xs.length=m ∧ Down xs) :
    (m : Int)*blockJumps bs ≤
      2*(m : Int)*squares bs.flatten-squares (groupDuplicate bs) := by
  have ha := aggregate_energy m bs h
  rw [group_energy_identity m bs (fun xs hx => (h xs hx).1)] at ha
  exact ha

theorem nonmonotone_falsifier :
    (3:Int)*jumpEnergy [0,1,0] > 2*blockLoss [0,1,0] := by decide

theorem half_constant_sharp :
    (2:Int)*jumpEnergy [1,0] = 2*blockLoss [1,0] ∧
      0 < jumpEnergy [1,0] := by decide

theorem persistence_falsifier :
    total [0,10]-total [0,0] < (2:Int)*(10-0) := by decide

#print axioms pairEnergy_eq
#print axioms endpoint_energy
#print axioms jump_range
#print axioms block_energy_loss
#print axioms boundary_persistence
#print axioms actual_boundary_persistence
#print axioms aggregate_energy
#print axioms group_energy_identity
#print axioms grid_energy_loss
#print axioms nonmonotone_falsifier
#print axioms half_constant_sharp
#print axioms persistence_falsifier

end Erdos845Upper.Grid
