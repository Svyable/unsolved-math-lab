import FangOwnership

/-!
# Missing-multiple moment ladder

Exact finite strengthening of the cutoff inequality in PR #68
(COVER-ZERO-ALL-MODULUS-GATE.md, f6176bbe76fb07be7f52cfa14a4c9f216e18087d).
Uses the certified multiplicity function of PR #66. Unlike strict cover,
the holes here refer to the entire mark set. No Sidon assumption is
required for this combinatorial implication.

Distinct positive missing multiples of q beyond B have spacing at least q.
Their sum of squares is bounded below by a full arithmetic ladder, not
only by the number of terms times the cutoff squared. A sufficiently small
moment therefore forces actual global holes and triangular missing weight.
The existence of such a modulus on the saturation profile remains open.
-/
namespace FangMomentLadder

open FangOwnership

set_option maxHeartbeats 4000000

def holes (A : List Nat) (B : Nat) : List Nat :=
  (List.range (B+1)).filter fun d =>
    decide (0 < d) && decide (multiplicity A d = 0)

def squares : List Nat → Nat
  | [] => 0
  | x::xs => x*x + squares xs

/-- Sum of the first n squares of a progression starting at a with gap q. -/
def ladder (q a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a*a + ladder q (a+q) n

private theorem pairwise_filter {R : Nat → Nat → Prop} (p : Nat → Bool)
    {xs : List Nat} (h : xs.Pairwise R) : (xs.filter p).Pairwise R := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    have ht' := ih ht
    cases hp : p x
    · simpa [List.filter, hp] using ht'
    · have h' : (x :: xs.filter p).Pairwise R :=
        List.pairwise_cons.mpr ⟨fun y hy => hh y (List.mem_filter.mp hy).1, ht'⟩
      simpa [List.filter, hp] using h'

private theorem squares_filter_le (xs : List Nat) (p : Nat → Bool) :
    squares (xs.filter p) ≤ squares xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases hp : p x
    · have h : squares (xs.filter p) ≤ x*x + squares xs := by omega
      simpa [List.filter, hp, squares] using h
    · have h := Nat.add_le_add_left ih (x*x)
      simpa [List.filter, hp, squares] using h

private theorem split_length (xs : List Nat) (B : Nat) :
    (xs.filter fun d => decide (d ≤ B)).length +
      (xs.filter fun d => decide (B < d)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ≤ B
    · have hn : ¬ B < x := by omega
      simp [List.filter, hx, hn]
      omega
    · have hp : B < x := by omega
      simp [List.filter, hx, hp]
      omega

theorem ladder_mono_count (q a m n : Nat) (h : m ≤ n) :
    ladder q a m ≤ ladder q a n := by
  induction n generalizing a m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      change a*a + ladder q (a+q) m ≤ a*a + ladder q (a+q) n
      apply Nat.add_le_add_left
      apply ih
      omega

/-- Every spaced list lying at or above a pays the whole ladder. -/
theorem ladder_le_squares {q a : Nat} {xs : List Nat}
    (h : xs.Pairwise (fun x y => x+q ≤ y))
    (ha : ∀ x ∈ xs, a ≤ x) :
    ladder q a xs.length ≤ squares xs := by
  induction xs generalizing a with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    have hax : a ≤ x := ha x (by simp)
    have htail : ∀ y ∈ xs, a+q ≤ y := by
      intro y hy
      exact Nat.le_trans (Nat.add_le_add_right hax q) (hh y hy)
    have hi := ih ht htail
    change a*a + ladder q (a+q) xs.length ≤ x*x + squares xs
    exact Nat.add_le_add (Nat.mul_le_mul hax hax) hi

theorem ladder_constant_lower (q a n : Nat) :
    n*(a*a) ≤ ladder q a n := by
  induction n generalizing a with
  | zero => simp [ladder]
  | succ n ih =>
    have hsq : a*a ≤ (a+q)*(a+q) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hm := Nat.mul_le_mul_left n hsq
    have ht := ih (a+q)
    rw [Nat.succ_mul]
    change n*(a*a)+a*a ≤ a*a + ladder q (a+q) n
    omega

/-- A quantitative gain over charging every slot the same cutoff price. -/
theorem ladder_gain (q a n : Nat) :
    a*a + n*((a+q)*(a+q)) ≤ ladder q a (n+1) := by
  exact Nat.add_le_add_left (ladder_constant_lower q (a+q) n) _

theorem holes_mem {A : List Nat} {B d : Nat} :
    d ∈ holes A B ↔ 0 < d ∧ d ≤ B ∧ multiplicity A d = 0 := by
  unfold holes
  rw [List.mem_filter]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- No other ownership or cover predicate is used. The small distances
of a spaced missing list inject into the genuine global holes. -/
theorem spaced_moment_bound (A : List Nat) (B q : Nat) (xs : List Nat)
    (hq : 0 < q) (hs : xs.Pairwise (fun x y => x+q ≤ y))
    (hm : ∀ d ∈ xs, 0 < d ∧ multiplicity A d = 0) :
    ladder q (B+1) (xs.length - (holes A B).length) ≤ squares xs := by
  let lo := xs.filter fun d => decide (d ≤ B)
  let hi := xs.filter fun d => decide (B < d)
  have hlo : lo.Pairwise (fun x y => x+q ≤ y) :=
    pairwise_filter _ hs
  have hhi : hi.Pairwise (fun x y => x+q ≤ y) :=
    pairwise_filter _ hs
  have hnd : lo.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hlo.imp (fun a b h => by omega)
  have hsub : lo ⊆ holes A B := by
    intro d hd
    obtain ⟨hdx,hdb⟩ := List.mem_filter.mp hd
    have hb : d ≤ B := of_decide_eq_true hdb
    obtain ⟨hp,hz⟩ := hm d hdx
    exact holes_mem.mpr ⟨hp,hb,hz⟩
  have hcap : lo.length ≤ (holes A B).length :=
    List.Nodup.length_le_of_subset hnd hsub
  have hsplit : lo.length + hi.length = xs.length := split_length xs B
  have hlen : xs.length - (holes A B).length ≤ hi.length := by omega
  have hbase : ∀ d ∈ hi, B+1 ≤ d := by
    intro d hd
    have h : B < d := of_decide_eq_true (List.mem_filter.mp hd).2
    omega
  exact Nat.le_trans (ladder_mono_count q (B+1) _ _ hlen)
    (Nat.le_trans (ladder_le_squares hhi hbase) (squares_filter_le xs _))

/-- A list of increasing positive indices of missing multiples.
No upper bound on the modulus or the indices is assumed. -/
def MissingMultiples (A : List Nat) (q : Nat) (hs : List Nat) : Prop :=
  hs.Pairwise (fun a b => a < b) ∧
    ∀ h ∈ hs, 0 < h ∧ multiplicity A (q*h) = 0

theorem mapped_spacing (q : Nat) (hs : List Nat)
    (h : hs.Pairwise (fun a b => a < b)) :
    (hs.map fun x => q*x).Pairwise (fun a b => a+q ≤ b) := by
  rw [List.pairwise_map]
  apply h.imp
  intro a b hab
  have hm : q*(a+1) ≤ q*b := Nat.mul_le_mul_left q (by omega)
  simpa [Nat.mul_add] using hm

theorem squares_map_mul (q : Nat) (hs : List Nat) :
    squares (hs.map fun h => q*h) = q*q*squares hs := by
  induction hs with
  | nil => simp [squares]
  | cons h hs ih =>
    simp only [List.map_cons, squares, ih, Nat.mul_add]
    ac_rfl

/-- All-modulus ladder bound, in exact integer units.
Multiplying both sides by q gives the numerator of Fang's moment. -/
theorem missing_multiple_ladder (A : List Nat) (B q : Nat) (hs : List Nat)
    (hq : 0 < q) (hm : MissingMultiples A q hs) :
    ladder q (B+1) (hs.length - (holes A B).length) ≤ q*q*squares hs := by
  have hz : ∀ d ∈ hs.map (fun x => q*x), 0 < d ∧ multiplicity A d = 0 := by
    intro d hd
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hp,hz⟩ := hm.2 h hh
    exact ⟨Nat.mul_pos hq hp,hz⟩
  have h := spaced_moment_bound A B q (hs.map fun x => q*x)
    hq (mapped_spacing q hs hm.1) hz
  simpa only [List.length_map, squares_map_mul] using h

theorem fang_moment_numerator (A : List Nat) (B q : Nat) (hs : List Nat)
    (hq : 0 < q) (hm : MissingMultiples A q hs) :
    q * ladder q (B+1) (hs.length - (holes A B).length) ≤ q^3 * squares hs := by
  have h := Nat.mul_le_mul_left q (missing_multiple_ladder A B q hs hq hm)
  simpa [Nat.pow_succ, Nat.mul_assoc] using h

/-- Exact inverse: if the moment falls below the ladder with r holes,
there are strictly more than r GLOBAL missing distances below B. -/
theorem small_moment_forces_holes (A : List Nat) (B q r : Nat) (hs : List Nat)
    (hq : 0 < q) (hm : MissingMultiples A q hs)
    (small : q*q*squares hs < ladder q (B+1) (hs.length-r)) :
    r < (holes A B).length := by
  by_cases h : r < (holes A B).length
  · exact h
  · have hlen : hs.length-r ≤ hs.length-(holes A B).length := by omega
    have h1 := ladder_mono_count q (B+1) _ _ hlen
    have h2 := missing_multiple_ladder A B q hs hq hm
    omega

/-- An arbitrary nonnegative integer-weighted GLOBAL missing sum. -/
def missingWeight (A : List Nat) (H : Nat) (W : Nat → Nat) : Nat :=
  ((holes A H).map W).sum

theorem holes_succ (A : List Nat) (B : Nat) :
    holes A (B+1) =
      holes A B ++ (if multiplicity A (B+1) = 0 then [B+1] else []) := by
  unfold holes
  rw [List.range_succ, List.filter_append]
  have hp : 0 < B+1 := by omega
  by_cases hz : multiplicity A (B+1) = 0 <;> simp [hp,hz]

theorem missingWeight_mono (A : List Nat) (W : Nat → Nat) {B H : Nat}
    (h : B ≤ H) : missingWeight A B W ≤ missingWeight A H W := by
  induction H with
  | zero =>
    have he : B = 0 := by omega
    subst B
    exact Nat.le_refl _
  | succ H ih =>
    by_cases he : B = H+1
    · rw [he]
    · have hb : B ≤ H := by omega
      have hprev := ih hb
      have hnext : missingWeight A H W ≤ missingWeight A (H+1) W := by
        unfold missingWeight
        rw [holes_succ, List.map_append, List.sum_append]
        omega
      exact Nat.le_trans hprev hnext

private theorem weight_floor (xs : List Nat) (W : Nat → Nat) (c : Nat)
    (h : ∀ d ∈ xs, c ≤ W d) : xs.length*c ≤ (xs.map W).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : c ≤ W x := h x (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    change (xs.length+1)*c ≤ W x + (xs.map W).sum
    rw [Nat.add_mul]
    omega

/-- Transfer a global hole count to any finite nonnegative weight that
has a uniform floor on the cutoff interval. -/
theorem weighted_gap_from_holes (A : List Nat) (B H c : Nat) (W : Nat → Nat)
    (hBH : B ≤ H) (floor : ∀ d, 0 < d → d ≤ B → c ≤ W d) :
    (holes A B).length*c ≤ missingWeight A H W := by
  have h := weight_floor (holes A B) W c (fun d hd =>
    floor d (holes_mem.mp hd).1 (holes_mem.mp hd).2.1)
  exact Nat.le_trans h (missingWeight_mono A W hBH)

/-- The composed finite certificate: a small moment forces a weighted
global missing cost. No strict-cover substitution is made. -/
theorem small_moment_forces_weighted_gap (A : List Nat) (B H q r c : Nat)
    (hs : List Nat) (W : Nat → Nat) (hq : 0 < q) (hm : MissingMultiples A q hs)
    (hBH : B ≤ H) (floor : ∀ d, 0 < d → d ≤ B → c ≤ W d)
    (small : q*q*squares hs < ladder q (B+1) (hs.length-r)) :
    (r+1)*c ≤ missingWeight A H W := by
  have hr := small_moment_forces_holes A B q r hs hq hm small
  exact Nat.le_trans (Nat.mul_le_mul_right c (by omega : r+1 ≤ (holes A B).length))
    (weighted_gap_from_holes A B H c W hBH floor)

/-- Triangular (unnormalized) autocorrelation weight at width H.
Dividing by H^2 recovers the finite boxcar missing-defect term. -/
theorem small_moment_forces_triangular_gap (A : List Nat) (B H q r : Nat)
    (hs : List Nat) (hq : 0 < q) (hm : MissingMultiples A q hs)
    (hBH : B ≤ H)
    (small : q*q*squares hs < ladder q (B+1) (hs.length-r)) :
    (r+1)*(H-B) ≤ missingWeight A H (fun d => H-d) :=
  small_moment_forces_weighted_gap A B H q r (H-B) hs (fun d => H-d)
    hq hm hBH (fun d _ hd => by omega) small

end FangMomentLadder

#print axioms FangMomentLadder.ladder_mono_count
#print axioms FangMomentLadder.ladder_le_squares
#print axioms FangMomentLadder.ladder_constant_lower
#print axioms FangMomentLadder.ladder_gain
#print axioms FangMomentLadder.holes_mem
#print axioms FangMomentLadder.spaced_moment_bound
#print axioms FangMomentLadder.mapped_spacing
#print axioms FangMomentLadder.squares_map_mul
#print axioms FangMomentLadder.missing_multiple_ladder
#print axioms FangMomentLadder.fang_moment_numerator
#print axioms FangMomentLadder.small_moment_forces_holes
#print axioms FangMomentLadder.holes_succ
#print axioms FangMomentLadder.missingWeight_mono
#print axioms FangMomentLadder.weighted_gap_from_holes
#print axioms FangMomentLadder.small_moment_forces_weighted_gap
#print axioms FangMomentLadder.small_moment_forces_triangular_gap
