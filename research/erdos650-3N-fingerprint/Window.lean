import Lean.Elab.Tactic.Omega

namespace ThreeNWindow

/-- Open interval of length 3N with integer lower endpoint x. -/
def InOpen3N (x N b : Nat) : Prop :=
  x < b ∧ b < x + 3*N

/-- Canonical kth multiple of a following integer x. -/
def NextMultiple (x a k : Nat) : Nat :=
  (x/a + k) * a

/-- Fully explicit neighborhood membership: no fictitious edge is
introduced merely by an AP-pattern condition. -/
def DivNeighbor (x N a b : Nat) : Prop :=
  InOpen3N x N b ∧ a ∣ b

/-- Every a<N contributes THREE consecutive integer multiples
to the open length-3N interval, for every integer starting point x.
This is a genuine arithmetic supply lemma for the 3N version of
Erdős #650 (the original 2N problem is solved independently). -/
theorem three_consecutive_multiples
    (x N a k : Nat) (ha : 0 < a)
    (hsmall : a < N) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    DivNeighbor x N a (NextMultiple x a k) := by
  have hrem : x % a < a := Nat.mod_lt x ha
  have hdivision : (x/a)*a + x%a = x := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod x a)
  have hform : NextMultiple x a k = (x/a)*a + k*a := by
    simp only [NextMultiple, Nat.add_mul]
  have hlo : a ≤ k*a := by
    have hh := Nat.mul_le_mul_right a hk1
    simpa using hh
  have hhi : k*a ≤ 3*a := Nat.mul_le_mul_right a hk3
  have h3 : 3*a < 3*N := by omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · omega
  · omega
  · unfold NextMultiple
    exact Nat.dvd_mul_left a (x/a+k)

/-- Even the largest permitted a=N has at least TWO consecutive
multiples in every open length-3N interval. -/
theorem two_consecutive_multiples
    (x N a k : Nat) (ha : 0 < a)
    (hbound : a ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    DivNeighbor x N a (NextMultiple x a k) := by
  have hrem : x % a < a := Nat.mod_lt x ha
  have hdivision : (x/a)*a + x%a = x := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod x a)
  have hform : NextMultiple x a k = (x/a)*a + k*a := by
    simp only [NextMultiple, Nat.add_mul]
  have hlo : a ≤ k*a := by
    have hh := Nat.mul_le_mul_right a hk1
    simpa using hh
  have hhi : k*a ≤ 2*a := Nat.mul_le_mul_right a hk2
  have hn : 0 < N := by omega
  have h3 : 2*a < 3*N := by omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · omega
  · omega
  · unfold NextMultiple
    exact Nat.dvd_mul_left a (x/a+k)

/-- The third multiple for a=N reappears if the start x is
not itself divisible by N; this isolates the unique possible
degree-two exceptional denominator a=N. -/
theorem endpoint_third_multiple
    (x N : Nat) (hN : 0 < N) (hrem : 0 < x%N) :
    DivNeighbor x N N (NextMultiple x N 3) := by
  have hmod : x%N < N := Nat.mod_lt x hN
  have hdivision : (x/N)*N + x%N = x := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod x N)
  have hform : NextMultiple x N 3 = (x/N)*N + 3*N := by
    simp only [NextMultiple, Nat.add_mul]
  refine ⟨⟨?_,?_⟩,?_⟩
  · omega
  · omega
  · unfold NextMultiple
    exact Nat.dvd_mul_left N (x/N+3)

/-- A set B of distinct candidate neighbors genuinely contains
ALL multiples of each denominator a in the selected open interval.
Keeping this strong cover predicate is essential: mere existence
of one three-term progression is not sufficient. -/
def CoversAllDivNeighbors (x N : Nat)
    (A B : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b : Nat, DivNeighbor x N a b → b ∈ B

/-- A three-term AP fingerprint supported by a target list. -/
def HasThreeStep (B : List Nat) (a : Nat) : Prop :=
  ∃ t : Nat, t ∈ B ∧ t+a ∈ B ∧ t+2*a ∈ B

/-- Any denominator a<N in a genuine full-neighborhood cover
forces its OWN difference a to be represented as a three-term AP
inside the same neighbor list B. -/
theorem cover_forces_three_step
    (x N a : Nat) (A B : List Nat)
    (hcover : CoversAllDivNeighbors x N A B)
    (ha : a ∈ A) (hapos : 0 < a) (hsmall : a < N) :
    HasThreeStep B a := by
  let t := NextMultiple x a 1
  have ht := (hcover a ha t)
    (three_consecutive_multiples x N a 1 hapos hsmall (by omega) (by omega))
  have hstep2 : t+a = NextMultiple x a 2 := by
    dsimp [t, NextMultiple]
    simp only [Nat.add_mul]
    omega
  have hstep3 : t+2*a = NextMultiple x a 3 := by
    dsimp [t, NextMultiple]
    simp only [Nat.add_mul]
    omega
  refine ⟨t,ht,?_,?_⟩
  · rw [hstep2]
    exact hcover a ha _
      (three_consecutive_multiples x N a 2 hapos hsmall (by omega) (by omega))
  · rw [hstep3]
    exact hcover a ha _
      (three_consecutive_multiples x N a 3 hapos hsmall (by omega) (by omega))

#print axioms three_consecutive_multiples
#print axioms two_consecutive_multiples
#print axioms endpoint_third_multiple
#print axioms cover_forces_three_step
end ThreeNWindow

namespace ThreeNWindow

/-- Exact single exceptional configuration: at the largest
denominator a=N, if the open interval starts at a multiple of N,
the canonical THIRD multiple lies precisely on the excluded
right endpoint. This is why the 3N Hall argument has a
degree-two boundary vertex. -/
theorem third_multiple_excluded_at_boundary
    (x N : Nat) (_hN : 0 < N) (hstart : N ∣ x) :
    ¬ InOpen3N x N (NextMultiple x N 3) := by
  have hmod : x%N=0 := Nat.mod_eq_zero_of_dvd hstart
  have hdiv : (x/N)*N = x := by
    have hh := Nat.div_add_mod x N
    simpa only [Nat.mul_comm, hmod, Nat.add_zero] using hh
  have hright : NextMultiple x N 3 = x+3*N := by
    simp only [NextMultiple, Nat.add_mul, hdiv]
  intro hx
  rw [hright] at hx
  exact Nat.lt_irrefl _ hx.2

/-- An exact, exhaustive third-multiple dichotomy for
positive denominators a<=N. The third multiple fails ONLY
for a=N with N|x. -/
theorem third_multiple_boundary_iff
    (x N a : Nat) (ha : 0<a) (haN : a≤N) :
    InOpen3N x N (NextMultiple x a 3) ↔
      a<N ∨ 0<x%a := by
  constructor
  · intro hx
    by_cases hlt : a<N
    · exact Or.inl hlt
    · have heq : a=N := by omega
      subst a
      by_cases hr : x%N=0
      · have hdiv : N ∣ x := Nat.dvd_of_mod_eq_zero hr
        exact False.elim (third_multiple_excluded_at_boundary
          x N (by omega) hdiv hx)
      · exact Or.inr (by
          have hrem : x%N<N := Nat.mod_lt x (by omega)
          omega)
  · intro h
    rcases h with hlt | hr
    · exact (three_consecutive_multiples x N a 3 ha hlt
        (by omega) (by omega)).1
    · by_cases hlt : a<N
      · exact (three_consecutive_multiples x N a 3 ha hlt
          (by omega) (by omega)).1
      · have heq : a=N := by omega
        subst a
        exact (endpoint_third_multiple x N (by omega) hr).1

#print axioms third_multiple_excluded_at_boundary
#print axioms third_multiple_boundary_iff
end ThreeNWindow
