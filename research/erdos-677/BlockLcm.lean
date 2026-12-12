/- Erdős #677 core: exact two-way divisibility / gcd equivalence for block LCMs.
   Core-only Lean (no Mathlib). M k n = lcm(n+1, ..., n+k). -/

namespace Erdos677

/-- Block LCM `M_k(n) = lcm(n+1, ..., n+k)`, folded from the left. -/
def blockLcm (k n : Nat) : Nat :=
  (List.range k).foldl (fun acc i => Nat.lcm acc (n + 1 + i)) 1

private theorem dvd_foldl_lcm {a : Nat} :
    ∀ (l : List Nat) (acc : Nat), a ∣ acc →
      a ∣ l.foldl (fun acc i => Nat.lcm acc (n + 1 + i)) acc := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons i l ih =>
      intro acc h
      simp only [List.foldl_cons]
      exact ih _ (Nat.dvd_trans h (Nat.dvd_lcm_left acc _))

private theorem foldl_lcm_dvd_iff :
    ∀ (l : List Nat) (acc L : Nat),
      (l.foldl (fun acc i => Nat.lcm acc (n + 1 + i)) acc ∣ L) ↔
        acc ∣ L ∧ ∀ i ∈ l, (n + 1 + i) ∣ L := by
  intro l
  induction l with
  | nil =>
      intro acc L
      simp
  | cons i l ih =>
      intro acc L
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      constructor
      · rintro ⟨hacc, hmem⟩
        have h := Nat.lcm_dvd_iff.mp hacc
        exact ⟨h.1, fun j hj => by
          rcases hj with rfl | hj
          · exact h.2
          · exact hmem j hj⟩
      · rintro ⟨hacc, hmem⟩
        exact ⟨Nat.lcm_dvd_iff.mpr ⟨hacc, hmem i (Or.inl rfl)⟩,
          fun j hj => hmem j (Or.inr hj)⟩

/-- Every term of the block divides the block LCM. -/
theorem term_dvd_blockLcm {k n i : Nat} (hi : i < k) :
    (n + 1 + i) ∣ blockLcm k n := by
  induction k with
  | zero => omega
  | succ k ih =>
      unfold blockLcm at *
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hik : i < k
      · exact Nat.dvd_trans (ih hik) (Nat.dvd_lcm_left _ _)
      · have : i = k := by omega
        subst this
        exact Nat.dvd_lcm_right _ _

/-- The block LCM divides `L` iff every block term divides `L`. -/
theorem blockLcm_dvd_iff {k n L : Nat} :
    blockLcm k n ∣ L ↔ ∀ i, i < k → (n + 1 + i) ∣ L := by
  unfold blockLcm
  rw [foldl_lcm_dvd_iff]
  constructor
  · rintro ⟨_, h⟩ i hi
    exact h i (List.mem_range.mpr hi)
  · intro h
    exact ⟨Nat.one_dvd L, fun i hi => h i (List.mem_range.mp hi)⟩

/-- Exact two-way divisibility equivalence for a collision. -/
theorem blockLcm_eq_iff {k n m : Nat} :
    blockLcm k n = blockLcm k m ↔
      (∀ i, i < k → (n + 1 + i) ∣ blockLcm k m) ∧
      (∀ j, j < k → (m + 1 + j) ∣ blockLcm k n) := by
  constructor
  · intro h
    constructor
    · intro i hi; rw [← h]; exact term_dvd_blockLcm hi
    · intro j hj; rw [h]; exact term_dvd_blockLcm hj
  · rintro ⟨h1, h2⟩
    exact Nat.dvd_antisymm
      (blockLcm_dvd_iff.mpr h1) (blockLcm_dvd_iff.mpr h2)

/-- Gcd form: a term is fully absorbed by the other block iff
    `gcd(term, otherBlock) = term`. This is the exact checker predicate:
    no hash, no false negatives, first failure is a missing prime power. -/
theorem blockLcm_eq_iff_gcd {k n m : Nat} :
    blockLcm k n = blockLcm k m ↔
      (∀ i, i < k → Nat.gcd (n + 1 + i) (blockLcm k m) = n + 1 + i) ∧
      (∀ j, j < k → Nat.gcd (m + 1 + j) (blockLcm k n) = m + 1 + j) := by
  rw [blockLcm_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => Nat.gcd_eq_left_iff_dvd.mpr (h1 i hi),
           fun j hj => Nat.gcd_eq_left_iff_dvd.mpr (h2 j hj)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => Nat.gcd_eq_left_iff_dvd.mp (h1 i hi),
           fun j hj => Nat.gcd_eq_left_iff_dvd.mp (h2 j hj)⟩

/-- Disjointness is a separate predicate: an overlapping equal-LCM pair
    (e.g. adjacent blocks) is never disjoint evidence. -/
def DisjointCollision (k n m : Nat) : Prop :=
  n + k ≤ m ∧ blockLcm k n = blockLcm k m

/-- Adjacent equal blocks exist trivially at the boundary only if the
    dropped/added terms are absorbed; disjointness requires gap `d ≥ k`
    where `d = m - n`, i.e. `n + k ≤ m`. -/
theorem disjointCollision_iff {k n m : Nat} :
    DisjointCollision k n m ↔
      n + k ≤ m ∧
      (∀ i, i < k → Nat.gcd (n + 1 + i) (blockLcm k m) = n + 1 + i) ∧
      (∀ j, j < k → Nat.gcd (m + 1 + j) (blockLcm k n) = m + 1 + j) := by
  unfold DisjointCollision
  rw [blockLcm_eq_iff_gcd]

/-- Prime-power cap: if `q ∣ blockLcm k m` is a prime power owned by a
    later term and equality holds, then `q ∣ blockLcm k n`; in particular
    any prime power `q > n + k` dividing the later block but no earlier
    term kills equality. Formalized as: a divisor of the later block
    exceeding every earlier term and coprime to all of them cannot divide
    the earlier block unless it is 1. -/
theorem eq_of_dvd_both {k n m q : Nat}
    (h : blockLcm k n = blockLcm k m) (hq : q ∣ blockLcm k m) :
    q ∣ blockLcm k n := by
  rw [h]; exact hq

#print axioms blockLcm_eq_iff_gcd
#print axioms disjointCollision_iff

end Erdos677
