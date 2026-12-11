import Lean
set_option warningAsError true

namespace SidonMoment

def squareSum : List Nat → Nat
  | [] => 0
  | x :: xs => x*x + squareSum xs

def lowCount (q H : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if q*x ≤ H then 1 else 0) + lowCount q H xs

/-- The cutoff budget for an arbitrary list of multiple indices. -/
theorem cutoff_budget (q H : Nat) (xs : List Nat) :
    H*H*xs.length ≤ q*q*squareSum xs + H*H*lowCount q H xs := by
  induction xs with
  | nil => simp [squareSum, lowCount]
  | cons x xs ih =>
    have hs : q*q*(x*x) = (q*x)*(q*x) := by ac_rfl
    by_cases hx : q*x ≤ H
    · simp only [List.length_cons, squareSum, lowCount, if_pos hx, Nat.mul_add, Nat.mul_one]
      omega
    · have hle : H ≤ q*x := by omega
      have hsq : H*H ≤ (q*x)*(q*x) :=
        Nat.le_trans (Nat.mul_le_mul_right H hle) (Nat.mul_le_mul_left (q*x) hle)
      rw [← hs] at hsq
      simp only [List.length_cons, squareSum, lowCount, if_neg hx, Nat.mul_add, Nat.zero_add, Nat.mul_one]
      omega

/-- If the number of low indices is bounded by the global hole count,
the remaining terms must pay the square of the cutoff. -/
theorem moment_lower (q H r : Nat) (xs : List Nat)
    (h : lowCount q H xs ≤ r) :
    H*H*(xs.length-r) ≤ q*q*squareSum xs := by
  have hb := cutoff_budget q H xs
  have hr := Nat.mul_le_mul_left (H*H) h
  by_cases ht : r ≤ xs.length
  · have he : xs.length = (xs.length-r)+r := by omega
    have hh : H*H*xs.length = H*H*(xs.length-r)+H*H*r := by
      calc
        H*H*xs.length = H*H*((xs.length-r)+r) := congrArg (fun n => H*H*n) he
        _ = _ := Nat.mul_add _ _ _
    omega
  · have hz : xs.length-r = 0 := by omega
    simp [hz]

/-- Reverse additive form: a small moment requires low missing indices.
Multiplication by q permits use in the cubic-in-q normalization. -/
theorem cubic_budget (q H r : Nat) (xs : List Nat)
    (h : lowCount q H xs ≤ r) :
    q*(H*H*xs.length) ≤ q*q*q*squareSum xs + q*(H*H*r) := by
  have hb := cutoff_budget q H xs
  have hr := Nat.mul_le_mul_left (H*H) h
  have ht : H*H*xs.length ≤ q*q*squareSum xs + H*H*r := by omega
  have hm := Nat.mul_le_mul_left q ht
  rw [Nat.mul_add] at hm
  have he : q*(q*q*squareSum xs) = q*q*q*squareSum xs := by ac_rfl
  rwa [he] at hm

#print axioms cutoff_budget
#print axioms moment_lower
#print axioms cubic_budget
/-- The concrete positive missing-distance list up to an integer cutoff. -/
def globalHoles (present : Nat → Bool) (H : Nat) : List Nat :=
  (List.range (H+1)).filter (fun d => decide (0 < d) && !present d)

def presentDifference (A : List Nat) (d : Nat) : Bool :=
  A.any (fun x => A.contains (x+d))

theorem lowCount_eq_filter (q H : Nat) (xs : List Nat) :
    lowCount q H xs = (xs.filter (fun x => decide (q*x ≤ H))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : q*x ≤ H <;> simp [lowCount, hx, ih, Nat.add_comm]

/-- Distinct positive missing multiple indices inject into the genuine
missing positive distances at or below the cutoff. -/
theorem lowCount_le_globalHoles (present : Nat → Bool) (q H : Nat)
    (xs : List Nat) (hq : 0 < q) (hn : xs.Nodup)
    (hp : ∀ x ∈ xs, 0 < x)
    (hm : ∀ x ∈ xs, present (q*x) = false) :
    lowCount q H xs ≤ (globalHoles present H).length := by
  let ys := (xs.filter (fun x => decide (q*x ≤ H))).map (fun x => q*x)
  have hnd : ys.Nodup := by
    change List.Pairwise (fun a b : Nat => a ≠ b) ys
    unfold ys
    apply List.Pairwise.map (R := fun a b : Nat => a ≠ b)
    · intro a b hab he
      exact hab (Nat.eq_of_mul_eq_mul_left hq he)
    · exact List.Pairwise.filter _ hn
  have hsub : ys ⊆ globalHoles present H := by
    intro d hd
    change d ∈ (xs.filter (fun x => decide (q*x ≤ H))).map (fun x => q*x) at hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    have hh := List.mem_filter.mp hx
    have hle : q*x ≤ H := of_decide_eq_true hh.2
    have hpos : 0 < q*x := Nat.mul_pos hq (hp x hh.1)
    have hmiss := hm x hh.1
    simp [globalHoles, List.mem_range, hpos, hmiss, show q*x < H+1 by omega]
  have hc := hnd.length_le_of_subset hsub
  simpa [ys, lowCount_eq_filter] using hc

/-- Exact integer form of the all-modulus inequality for actual mark lists.
No Sidon hypothesis is needed; only distinct positive missing multiples. -/
theorem actual_moment_lower (A xs : List Nat) (q H : Nat)
    (hq : 0 < q) (hn : xs.Nodup)
    (hp : ∀ x ∈ xs, 0 < x)
    (hm : ∀ x ∈ xs, presentDifference A (q*x) = false) :
    H*H*(xs.length-(globalHoles (presentDifference A) H).length) ≤
      q*q*squareSum xs :=
  moment_lower q H _ xs (lowCount_le_globalHoles _ q H xs hq hn hp hm)

/-- Additive reverse bound, with cubic modulus factor and no division. -/
theorem actual_cubic_budget (A xs : List Nat) (q H : Nat)
    (hq : 0 < q) (hn : xs.Nodup)
    (hp : ∀ x ∈ xs, 0 < x)
    (hm : ∀ x ∈ xs, presentDifference A (q*x) = false) :
    q*(H*H*xs.length) ≤ q*q*q*squareSum xs +
      q*(H*H*(globalHoles (presentDifference A) H).length) :=
  cubic_budget q H _ xs (lowCount_le_globalHoles _ q H xs hq hn hp hm)

#print axioms lowCount_eq_filter
#print axioms lowCount_le_globalHoles
#print axioms actual_moment_lower
#print axioms actual_cubic_budget
end SidonMoment
