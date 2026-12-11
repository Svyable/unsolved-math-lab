import Lean

/-!
# Endpoint ownership: finite algebra and exact obstruction

Standalone Lean 4 candidate, following PR #65 and PR #29.
A ledger consists of labelled positive-difference pairs, with a Boolean
recording whether both endpoints belong to the same component.
The generic lemmas do not assume that the ledger is realizable.
For a genuinely Sidon set with distinct marks, the ledger satisfies the
pointwise cap. The finite witness is constructed from actual labelled marks.

No asymptotic D-gap, inverse completeness, or improved Sidon bound is claimed.
-/

namespace EndpointOwnership

def countBy {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: as => (if p a then 1 else 0) + countBy p as

theorem count_split {α : Type} (p q : α → Bool) (xs : List α) :
    countBy p xs =
      countBy (fun a => p a && q a) xs +
      countBy (fun a => p a && !q a) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp [countBy, hp, hq] <;> omega

/-- Number of unordered pairs of distinct owners of one difference. -/
def collisions : Nat → Nat
  | 0 => 0
  | n + 1 => collisions n + n

theorem collision_split (i x : Nat) :
    collisions (i + x) =
      collisions i + collisions x + i * x := by
  induction x with
  | zero => simp [collisions]
  | succ x ih =>
    change collisions (i + x) + (i + x) =
      collisions i + (collisions x + x) + i * (x + 1)
    rw [ih, Nat.mul_succ]
    omega

/-- The local ownership capacity is strictly stronger than internal uniqueness. -/
theorem cap_iff (i x : Nat) :
    i + x ≤ 1 ↔ i ≤ 1 ∧ x ≤ 1 ∧ (i = 0 ∨ x = 0) := by
  omega

theorem cross_charges_hole (i x : Nat) (h : i + x ≤ 1) (hx : 0 < x) :
    i = 0 ∧ x = 1 := by omega

/-- Under the Sidon cap a strict hole is either globally missing or occupied
by exactly one cross pair. These alternatives are disjoint. -/
theorem hole_partition (i x : Nat) (h : i + x ≤ 1) :
    (i = 0 ↔ i + x = 0 ∨ x = 1) ∧
    ¬ (i + x = 0 ∧ x = 1) := by omega

/-- Natural-number weights, sufficient for exact triangular windows H-d. -/
def weightedCount (w : Nat → Nat) (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | d :: ds => (if p d then w d else 0) + weightedCount w p ds

theorem weighted_mono (w : Nat → Nat) (p q : Nat → Bool)
    (h : ∀ d, p d = true → q d = true) (ds : List Nat) :
    weightedCount w p ds ≤ weightedCount w q ds := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    have hd := h d
    cases hp : p d <;> cases hq : q d <;>
      simp [weightedCount, hp, hq] at * <;> omega

/-- The weighted strict-hole cost dominates the weighted number of cross
owners, when every difference has capacity one. The window is arbitrary. -/
theorem weighted_cross_le_strict_holes (I X w : Nat → Nat)
    (h : ∀ d, I d + X d ≤ 1) (ds : List Nat) :
    weightedCount w (fun d => decide (0 < X d)) ds ≤
      weightedCount w (fun d => decide (I d = 0)) ds := by
  apply weighted_mono
  intro d hd
  have hx : 0 < X d := of_decide_eq_true hd
  exact decide_eq_true (cross_charges_hole (I d) (X d) (h d) hx).1

/-- Exact triangular-window instance, in unnormalized integer units. -/
theorem triangular_cross_le_strict_holes (I X : Nat → Nat) (H : Nat)
    (h : ∀ d, I d + X d ≤ 1) :
    weightedCount (fun d => H - d) (fun d => decide (0 < X d))
      ((List.range H).map Nat.succ) ≤
    weightedCount (fun d => H - d) (fun d => decide (I d = 0))
      ((List.range H).map Nat.succ) :=
  weighted_cross_le_strict_holes I X (fun d => H - d) h _

/-! ## Actual finite positive-difference ledgers -/

abbrev Mark := Nat × Nat
abbrev Owner := Nat × Bool

/-- Marks have coordinates and component labels; each increasing pair
is recorded exactly once for a list of distinct coordinates. -/
def ledger (marks : List Mark) : List Owner :=
  marks.flatMap fun a =>
    (marks.filter fun b => decide (a.1 < b.1)).map fun b =>
      (b.1 - a.1, decide (a.2 = b.2))

def total (ls : List Owner) (d : Nat) : Nat :=
  countBy (fun a => decide (a.1 = d)) ls

def internal (ls : List Owner) (d : Nat) : Nat :=
  countBy (fun a => decide (a.1 = d) && a.2) ls

def cross (ls : List Owner) (d : Nat) : Nat :=
  countBy (fun a => decide (a.1 = d) && !a.2) ls

theorem ledger_split (ls : List Owner) (d : Nat) :
    total ls d = internal ls d + cross ls d :=
  by
    unfold total internal cross
    exact count_split (fun a : Owner => decide (a.1 = d)) (fun a : Owner => a.2) ls

theorem ledger_collision_split (ls : List Owner) (d : Nat) :
    collisions (total ls d) =
      collisions (internal ls d) + collisions (cross ls d) +
        internal ls d * cross ls d := by
  rw [ledger_split]
  exact collision_split _ _

def PointwiseSidon (ls : List Owner) : Prop :=
  ∀ d, total ls d ≤ 1

theorem sidon_ledger_weighted (ls : List Owner) (h : PointwiseSidon ls)
    (w : Nat → Nat) (ds : List Nat) :
    weightedCount w (fun d => decide (0 < cross ls d)) ds ≤
      weightedCount w (fun d => decide (internal ls d = 0)) ds := by
  apply weighted_cross_le_strict_holes
  intro d
  rw [← ledger_split]
  exact h d

/-! ## Exact ownership balance and quantitative interface -/

/-- The strict-hole cost includes the globally missing cost plus cross-owned
cost. It is an equality, not a substitution of one defect for another. -/
theorem weighted_hole_balance (I X w : Nat → Nat)
    (h : ∀ d, I d + X d ≤ 1) (ds : List Nat) :
    weightedCount w (fun d => decide (I d = 0)) ds =
      weightedCount w (fun d => decide (I d + X d = 0)) ds +
      weightedCount w (fun d => decide (0 < X d)) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d
    have hhead :
        (if decide (I d = 0) then w d else 0) =
          (if decide (I d + X d = 0) then w d else 0) +
          (if decide (0 < X d) then w d else 0) := by
      by_cases hi : I d = 0
      · by_cases hx : X d = 0
        · simp [hi, hx]
        · have hxpos : 0 < X d := by omega
          simp [hi, hx, hxpos]
      · have hx : X d = 0 := by omega
        simp [hi, hx]
    change (if decide (I d = 0) then w d else 0) +
      weightedCount w (fun e => decide (I e = 0)) ds =
      ((if decide (I d + X d = 0) then w d else 0) +
        weightedCount w (fun e => decide (I e + X e = 0)) ds) +
      ((if decide (0 < X d) then w d else 0) +
        weightedCount w (fun e => decide (0 < X e)) ds)
    omega


/-- The exact identity for a pointwise Sidon ledger. -/
theorem ledger_hole_balance (ls : List Owner) (h : PointwiseSidon ls)
    (w : Nat → Nat) (ds : List Nat) :
    weightedCount w (fun d => decide (internal ls d = 0)) ds =
      weightedCount w (fun d => decide (internal ls d + cross ls d = 0)) ds +
      weightedCount w (fun d => decide (0 < cross ls d)) ds := by
  apply weighted_hole_balance
  intro d
  rw [← ledger_split]
  exact h d

/-- A strict-hole lower bound transfers to a genuine global-hole lower
bound only after paying the cross-ownership upper bound. -/
theorem global_gap_of_strict_gap (I X w : Nat → Nat)
    (h : ∀ d, I d + X d ≤ 1) (ds : List Nat) (G B : Nat)
    (hl : G + B ≤ weightedCount w (fun d => decide (I d = 0)) ds)
    (hu : weightedCount w (fun d => decide (0 < X d)) ds ≤ B) :
    G ≤ weightedCount w (fun d => decide (I d + X d = 0)) ds := by
  have he := weighted_hole_balance I X w h ds
  omega

/-- Dual interface: if the profile forces more cross ownership than the
strict-hole budget allows, the pointwise cap is impossible. -/
theorem cap_impossible_of_cross_budget (I X w : Nat → Nat)
    (ds : List Nat) (B : Nat)
    (hh : weightedCount w (fun d => decide (I d = 0)) ds ≤ B)
    (hx : B < weightedCount w (fun d => decide (0 < X d)) ds) :
    ¬ (∀ d, I d + X d ≤ 1) := by
  intro h
  have he := weighted_cross_le_strict_holes I X w h ds
  omega

/-- Integer-weight bridge for counting short holes: if each selected
distance has weight at least c, its contribution is at least c times
its multiplicity in the chosen window list. -/
theorem weighted_floor (w : Nat → Nat) (p : Nat → Bool) (c : Nat)
    (h : ∀ d, p d = true → c ≤ w d) (ds : List Nat) :
    c * countBy p ds ≤ weightedCount w p ds := by
  induction ds with
  | nil => simp [countBy, weightedCount]
  | cons d ds ih =>
    cases hp : p d with
    | false => simpa [countBy, weightedCount, hp] using ih
    | true =>
      have hd := h d hp
      simp [countBy, weightedCount, hp, Nat.mul_add]
      omega

/-- Explicit quantitative moment-to-kernel interface on a short-hole list.
No assertion that the required number of short missing distances exists. -/
theorem short_holes_pay (I X : Nat → Nat) (H L : Nat)
    (ds : List Nat) (hs : ∀ d, d ∈ ds → d ≤ L) :
    (H - L) * countBy (fun d => decide (I d + X d = 0)) ds ≤
      weightedCount (fun d => H - d) (fun d => decide (I d + X d = 0)) ds := by
  have hh : ∀ d, d ∈ ds → (H - L) ≤ H - d := by
    intro d hd
    have := hs d hd
    omega
  generalize hp : (fun d => decide (I d + X d = 0)) = p
  clear hp hs
  induction ds with
  | nil => simp [countBy, weightedCount]
  | cons d ds ih =>
    have hd := hh d (by simp)
    have ht := ih (fun e he => hh e (by simp [he]))
    cases hb : p d with
    | false => simpa [countBy, weightedCount, hb] using ht
    | true =>
      simp [countBy, weightedCount, hb, Nat.mul_add]
      omega

/-- A pointwise quadratic majorant of the triangular kernel. All quantities
are natural numbers, so the kernel is truncated automatically. -/
theorem square_pays_triangle (H d : Nat) :
    H * H ≤ 2 * H * (H - d) + d * d := by
  by_cases h : H ≤ d
  · have hm : H * H ≤ d * d := Nat.mul_le_mul h h
    omega
  · let t := H - d
    have he : H = d + t := by dsimp [t]; omega
    have hh : H * H = d*d + (d*t + t*d) + t*t := by
      calc
        H * H = (d+t)*(d+t) := by rw [← he]
        _ = d*d + (d*t + t*d) + t*t := by
          simp only [Nat.add_mul, Nat.mul_add]
          omega
    have ht : H * t = d*t + t*t := by
      calc
        H * t = (d+t)*t := by rw [← he]
        _ = d*t + t*t := Nat.add_mul _ _ _
    have hc : t*d = d*t := Nat.mul_comm _ _
    change H * H ≤ 2 * H * t + d*d
    rw [Nat.mul_assoc]
    omega

/-- Moment-to-defect bridge: a selected short second moment forces positive
triangular mass whenever it lies below the count times H squared. The
selection predicate is arbitrary; applying it to missing distances in a
distinct window list gives the actual unnormalized global smoothing cost. -/
theorem moment_kernel_bound (H : Nat) (p : Nat → Bool) (ds : List Nat) :
    (H * H) * countBy p ds ≤
      (2 * H) * weightedCount (fun d => H - d) p ds +
      weightedCount (fun d => d*d) p ds := by
  induction ds with
  | nil => simp [countBy, weightedCount]
  | cons d ds ih =>
    cases hp : p d with
    | false => simpa [countBy, weightedCount, hp] using ih
    | true =>
      have hd := square_pays_triangle H d
      simp [countBy, weightedCount, hp, Nat.mul_add]
      omega

/-! ## Finite Fang block-law support witness from PR #65 -/

def marks : List Mark :=
  [(2,0),(10,0),(12,1),(35,1),(37,1),(38,1),(42,1),(45,2),(51,2)]

def exampleLedger : List Owner := ledger marks
def window : List Nat := (List.range 57).map Nat.succ

def mass (f : Nat → Nat) : Nat := (window.map f).sum

theorem witness_pair_count : exampleLedger.length = 36 := by decide

theorem witness_block_counts :
    ((marks.filter fun a => decide (1 ≤ a.1 ∧ a.1 ≤ 19)).length = 3) ∧
    ((marks.filter fun a => decide (20 ≤ a.1 ∧ a.1 ≤ 38)).length = 3) ∧
    ((marks.filter fun a => decide (39 ≤ a.1 ∧ a.1 ≤ 57)).length = 3) := by
  decide

theorem witness_cover_zero :
    ((List.range 8).map Nat.succ).all
      (fun d => decide (0 < internal exampleLedger d)) = true := by decide

theorem witness_internal_unique :
    window.all (fun d => decide (internal exampleLedger d ≤ 1)) = true := by decide

theorem witness_collision_two : total exampleLedger 2 = 2 := by decide

theorem witness_not_sidon : ¬ PointwiseSidon exampleLedger := by
  intro h
  have h2 := h 2
  rw [witness_collision_two] at h2
  omega

def coords : List Nat := marks.map Prod.fst

theorem witness_no_three_ap :
    coords.all (fun a => coords.all (fun b => coords.all (fun c =>
      !(decide (a < b ∧ b < c ∧ a + c = 2 * b))))) = true := by decide

theorem witness_collision_totals :
    mass (fun d => collisions (internal exampleLedger d)) = 0 ∧
    mass (fun d => internal exampleLedger d * cross exampleLedger d) = 5 ∧
    mass (fun d => collisions (cross exampleLedger d)) = 3 ∧
    mass (fun d => collisions (total exampleLedger d)) = 8 := by decide

#print axioms count_split
#print axioms collision_split
#print axioms cap_iff
#print axioms cross_charges_hole
#print axioms hole_partition
#print axioms weighted_mono
#print axioms weighted_cross_le_strict_holes
#print axioms triangular_cross_le_strict_holes
#print axioms ledger_split
#print axioms ledger_collision_split
#print axioms sidon_ledger_weighted
#print axioms weighted_hole_balance
#print axioms ledger_hole_balance
#print axioms global_gap_of_strict_gap
#print axioms cap_impossible_of_cross_budget
#print axioms weighted_floor
#print axioms short_holes_pay
#print axioms square_pays_triangle
#print axioms moment_kernel_bound
#print axioms witness_pair_count
#print axioms witness_block_counts
#print axioms witness_cover_zero
#print axioms witness_internal_unique
#print axioms witness_collision_two
#print axioms witness_not_sidon
#print axioms witness_no_three_ap
#print axioms witness_collision_totals

end EndpointOwnership
