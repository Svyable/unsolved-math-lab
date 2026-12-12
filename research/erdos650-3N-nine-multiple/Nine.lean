import Window
import Fingerprint

namespace ThreeNWindow

/-- Any finite number k of canonical multiples fit in an open 3N
interval whenever k*a < 3N. Crucially, the lower edge is open,
so the first multiple is the one following x. -/
theorem canonical_multiple_in_window
    (x N a k : Nat)
    (ha : 0 < a) (hk : 1 ≤ k)
    (hfit : k*a < 3*N) :
    DivNeighbor x N a (NextMultiple x a k) := by
  have hrem : x%a < a := Nat.mod_lt x ha
  have hdiv : (x/a)*a + x%a = x := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod x a
  have hform : NextMultiple x a k = (x/a)*a + k*a := by
    simp only [NextMultiple, Nat.add_mul]
  have hlower : a ≤ k*a := by
    simpa using Nat.mul_le_mul_right a hk
  refine ⟨⟨?_,?_⟩,?_⟩
  · omega
  · omega
  · unfold NextMultiple
    exact Nat.dvd_mul_left a (x/a+k)

/-- Nine guaranteed distinct neighbors of a if 9*a<3N.
This is the exact arithmetical degree restriction missed by the
coarser AP fingerprint. -/
def NineCanonical (x a : Nat) : List Nat :=
  (List.range 9).map (fun j => NextMultiple x a (j+1))

theorem nine_canonical_length (x a : Nat) :
    (NineCanonical x a).length = 9 := by
  simp [NineCanonical]

theorem nine_canonical_nodup (x a : Nat)
    (ha : 0 < a) :
    (NineCanonical x a).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.map
    (fun j => NextMultiple x a (j+1))
    (fun i j hij => by
      have hineq : x/a+i+1 < x/a+j+1 := by omega
      have hmul : (x/a+i+1)*a < (x/a+j+1)*a :=
        Nat.mul_lt_mul_of_pos_right hineq ha
      intro heq
      exact (Nat.ne_of_lt hmul) (by
        simpa only [NextMultiple, Nat.add_assoc] using heq))
    List.pairwise_lt_range

theorem nine_canonical_full_cover
    (x N a : Nat) (A B : List Nat)
    (ha : a ∈ A) (hapos : 0<a)
    (hfit : 9*a < 3*N)
    (hcover : CoversAllDivNeighbors x N A B) :
    ∀ b ∈ NineCanonical x a, b ∈ B := by
  intro b hb
  obtain ⟨j,hj,hjb⟩ := List.mem_map.mp hb
  have hj9 : j<9 := List.mem_range.mp hj
  subst b
  apply hcover a ha
  apply canonical_multiple_in_window x N a (j+1) hapos
    (by omega)
  have hm : (j+1)*a ≤ 9*a :=
    Nat.mul_le_mul_right a (by omega)
  omega

/-- Direct nine-neighbor degree lower bound for a genuine full
divisibility neighborhood, valid for arbitrary x and N. -/
theorem nine_multiple_degree_obstruction
    (x N a : Nat) (A B : List Nat)
    (ha : a ∈ A) (hapos : 0<a)
    (hfit : 9*a < 3*N)
    (hcover : CoversAllDivNeighbors x N A B) :
    9 ≤ B.length := by
  have hsub : NineCanonical x a ⊆ B :=
    nine_canonical_full_cover x N a A B ha hapos hfit hcover
  have hlen : (NineCanonical x a).length ≤ B.length :=
    List.Nodup.length_le_of_subset
      (nine_canonical_nodup x a hapos) hsub
  simpa only [nine_canonical_length] using hlen

/-- CRITICAL NECESSARY CONDITION for an eight-neighbor counterexample:
EVERY positive denominator in A must satisfy 3N ≤ 9a.
Thus small denominators are excluded without using a Hall argument.
This bound is independent of whether the AP-fingerprint conjecture
EightPointAPRigidity is true. -/
theorem eight_neighbor_forces_large_denominators
    (x N : Nat) (A B : List Nat)
    (hcover : CoversAllDivNeighbors x N A B)
    (hB8 : B.length ≤ 8)
    (hapos : ∀ a ∈ A, 0<a) :
    ∀ a ∈ A, 3*N ≤ 9*a := by
  intro a ha
  by_cases hfit : 9*a < 3*N
  · have h9 := nine_multiple_degree_obstruction
      x N a A B ha (hapos a ha) hfit hcover
    omega
  · omega

/-- The bound is not merely a fixed-N computation:
for any n, a single positive denominator a with 9a<3N
cannot be assigned only eight genuine neighbor integers. -/
theorem no_eight_neighbors_with_small_denominator
    (x N a : Nat) (hapos : 0<a) (hfit : 9*a<3*N) :
    ∀ B : List Nat, B.length≤8 →
      ¬ CoversAllDivNeighbors x N [a] B := by
  intro B hB hcover
  have hdeg := nine_multiple_degree_obstruction
    x N a [a] B (by simp) hapos hfit hcover
  omega

#print axioms canonical_multiple_in_window
#print axioms nine_canonical_length
#print axioms nine_canonical_nodup
#print axioms nine_canonical_full_cover
#print axioms nine_multiple_degree_obstruction
#print axioms eight_neighbor_forces_large_denominators
#print axioms no_eight_neighbors_with_small_denominator
end ThreeNWindow

namespace ThreeNWindow

/-- The degree-nine cutoff is SHARP, at every positive scale:
take N=3a and x=0. The open 3N window is (0,9a), with
exactly the eight multiples a,2a,...,8a. -/
def EightMultiples (a : Nat) : List Nat :=
  (List.range 8).map (fun j => (j+1)*a)

theorem eight_multiples_length (a : Nat) :
    (EightMultiples a).length = 8 := by
  simp [EightMultiples]

theorem eight_multiples_nodup (a : Nat) (ha : 0<a) :
    (EightMultiples a).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.map
    (fun j => (j+1)*a)
    (fun i j hij => by
      have hl : i+1 < j+1 := by omega
      have hm := Nat.mul_lt_mul_of_pos_right hl ha
      exact Nat.ne_of_lt hm)
    List.pairwise_lt_range

theorem eight_multiples_sharp_boundary
    (a : Nat) (_ha : 0<a) :
    CoversAllDivNeighbors 0 (3*a) [a] (EightMultiples a) := by
  intro d hd b hb
  have heq : d=a := by simpa using hd
  subst d
  obtain ⟨k,hbk⟩ := hb.2
  have hwin : 0<b ∧ b < (0:Nat)+3*(3*a) := hb.1
  have hkpos : 0<k := by
    by_cases hz : k=0
    · subst k
      simp at hbk
      omega
    · omega
  have hklt : k<9 := by
    by_cases hb9 : 9≤k
    · have hmul : 9*a≤a*k := by
        simpa only [Nat.mul_comm] using (Nat.mul_le_mul_left a hb9)
      omega
    · omega
  unfold EightMultiples
  apply List.mem_map.mpr
  refine ⟨k-1, List.mem_range.mpr (by omega), ?_⟩
  have hks : k-1+1=k := by omega
  simpa [hks, Nat.mul_comm] using hbk.symm

/-- No universal stronger degree-nine lower bound holds at the
critical equality 9a=3N: the explicit 8-vertex neighborhood
witness covers the ENTIRE arithmetic divisor neighborhood. -/
theorem nine_degree_strict_boundary_falsifier (a : Nat) (ha : 0<a) :
    ∃ B : List Nat,
      B.Nodup ∧ B.length=8 ∧
      CoversAllDivNeighbors 0 (3*a) [a] B := by
  exact ⟨EightMultiples a,eight_multiples_nodup a ha,
    eight_multiples_length a,eight_multiples_sharp_boundary a ha⟩

#print axioms eight_multiples_nodup
#print axioms eight_multiples_sharp_boundary
#print axioms nine_degree_strict_boundary_falsifier
end ThreeNWindow

namespace ThreeNWindow

/-- Entirely kernel-decided *finite arithmetic cardinality*:
for every positive N≤11, at most eight positive integers a≤N
can satisfy the necessary eight-neighbor condition 3N≤9a.
This is a universal statement for N in the exact finite range,
not merely a test of selected sample inputs A. -/
theorem degree_allowed_denominator_count
    (N : Nat) (hN : N≤11) :
    ((List.range (N+1)).filter
      (fun a => decide (0<a ∧ 3*N≤9*a))).length ≤ 8 := by
  have hm : N<12 := by omega
  have hfinite : ∀ N : Fin 12,
      ((List.range (N.val+1)).filter
        (fun a => decide (0<a ∧ 3*N.val≤9*a))).length ≤ 8 := by
    decide
  exact hfinite ⟨N,hm⟩

/-- Unconditional Hall neighborhood bound at size nine for ALL
positive distinct integer denominator sets A⊆[1,N], N≤11,
and ALL integer open interval starts x. No conjecture about
arbitrary 8-point AP fingerprints is used. -/
theorem full_nine_denominators_force_nine_neighbors_small_N
    (x N : Nat) (A B : List Nat)
    (hN : N≤11)
    (hA : A.Nodup) (hA9 : A.length=9)
    (hbound : ∀ a ∈ A, 0<a ∧ a≤N)
    (hcover : CoversAllDivNeighbors x N A B) :
    9 ≤ B.length := by
  by_cases h9 : 9≤B.length
  · exact h9
  · have hB8 : B.length≤8 := by omega
    have hlarge := eight_neighbor_forces_large_denominators
      x N A B hcover hB8
      (fun a ha => (hbound a ha).1)
    have hsub : A ⊆
        (List.range (N+1)).filter
          (fun a => decide (0<a ∧ 3*N≤9*a)) := by
      intro a ha
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by
        have hle := (hbound a ha).2
        omega),?_⟩
      exact decide_eq_true ⟨(hbound a ha).1,hlarge a ha⟩
    have hcard := List.Nodup.length_le_of_subset hA hsub
    have hmax := degree_allowed_denominator_count N hN
    omega

/-- Explicit sharpness of the finite threshold N≤11: for N=12,
the full nine-denominator set {4,5,...,12} evades the
single-denominator nine-multiple degree obstruction.
This does NOT say it has only eight actual neighbors; it shows
why a different two-denominator intersection argument is needed. -/
theorem threshold_N12_single_degree_fails :
    let A : List Nat := [4,5,6,7,8,9,10,11,12]
    A.Nodup ∧ A.length=9 ∧
    (∀ a ∈ A, 0<a ∧ a≤12 ∧ 3*12≤9*a) := by
  decide

#print axioms degree_allowed_denominator_count
#print axioms full_nine_denominators_force_nine_neighbors_small_N
#print axioms threshold_N12_single_degree_fails

end ThreeNWindow

namespace ThreeNWindow

/-- The first eight canonical multiples of a positive denominator. -/
def EightCanonical (x a : Nat) : List Nat :=
  (List.range 8).map (fun j => NextMultiple x a (j+1))

theorem eight_canonical_nodup (x a : Nat) (ha : 0<a) :
    (EightCanonical x a).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.map
    (fun j => NextMultiple x a (j+1))
    (fun i j hij => by
      have hlt : x/a+i+1 < x/a+j+1 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hlt ha
      intro heq
      exact (Nat.ne_of_lt hmul) (by
        simpa [NextMultiple, Nat.add_assoc] using heq))
    List.pairwise_lt_range

theorem eight_canonical_cover
    (x N a : Nat) (A B : List Nat)
    (hcover : CoversAllDivNeighbors x N A B)
    (ha : a∈A) (hapos : 0<a)
    (hfit : 8*a<3*N) :
    ∀ t ∈ EightCanonical x a, t ∈ B := by
  intro t ht
  obtain ⟨j,hj,hjt⟩ := List.mem_map.mp ht
  have hlt : j<8 := List.mem_range.mp hj
  subst t
  apply hcover a ha
  apply canonical_multiple_in_window
    x N a (j+1) hapos (by omega)
  have hm : (j+1)*a≤8*a :=
    Nat.mul_le_mul_right a (by omega)
  omega

/-- Two incompatible denominators already FORCE nine distinct
neighbors if the first one supplies eight consecutive multiples
and the second supplies two. This captures the modulo/lcm
interaction ignored by one-denominator degree estimates. -/
theorem incompatible_companion_nine_degree
    (x N a b : Nat) (A B : List Nat)
    (hcover : CoversAllDivNeighbors x N A B)
    (ha : a∈A) (hb : b∈A)
    (hapos : 0<a) (hbpos : 0<b)
    (hfit8 : 8*a<3*N) (hfit2 : 2*b<3*N)
    (hnot : ¬ a∣b) :
    9≤B.length := by
  let E := EightCanonical x a
  have he : E.Nodup := eight_canonical_nodup x a hapos
  have he8 : E.length=8 := by simp [E,EightCanonical]
  have hsub : E ⊆ B :=
    eight_canonical_cover x N a A B hcover ha hapos hfit8
  let t1 := NextMultiple x b 1
  let t2 := NextMultiple x b 2
  have ht1 : t1∈B := hcover b hb t1
    (canonical_multiple_in_window x N b 1 hbpos
      (by decide) (by omega))
  have ht2 : t2∈B := hcover b hb t2
    (canonical_multiple_in_window x N b 2 hbpos
      (by decide) hfit2)
  have hdiff : t2-t1=b := by
    dsimp [t1,t2,NextMultiple]
    simp only [Nat.add_mul]
    omega
  have hnotboth : ¬ (a∣t1 ∧ a∣t2) := by
    rintro ⟨hd1,hd2⟩
    have hd : a ∣ t2-t1 := Nat.dvd_sub hd2 hd1
    exact hnot (by simpa only [hdiff] using hd)
  have hnew : ∃ t∈B, ¬ a∣t := by
    by_cases hd1 : a∣t1
    · exact ⟨t2,ht2,fun hd2 => hnotboth ⟨hd1,hd2⟩⟩
    · exact ⟨t1,ht1,hd1⟩
  obtain ⟨t,ht,hnt⟩ := hnew
  have hnotmem : t∉E := by
    intro helem
    obtain ⟨j,hj,hjval⟩ := List.mem_map.mp helem
    have hd : a ∣ NextMultiple x a (j+1) := by
      unfold NextMultiple
      exact Nat.dvd_mul_left a (x/a+j+1)
    exact hnt (by simpa only [hjval] using hd)
  have hnodup : (t::E).Nodup :=
    List.nodup_cons.mpr ⟨hnotmem,he⟩
  have hsubset : t::E ⊆ B := by
    intro v hv
    rcases (List.mem_cons.mp hv) with rfl | hve
    · exact ht
    · exact hsub hve
  have hlen := List.Nodup.length_le_of_subset hnodup hsubset
  simp only [List.length_cons, he8] at hlen
  omega

#print axioms eight_canonical_nodup
#print axioms eight_canonical_cover
#print axioms incompatible_companion_nine_degree
end ThreeNWindow

namespace ThreeNWindow

/-- Combinatorial compression at N=12. Once the single-denominator
nine-multiple obstruction rules out a<4, a nine-element subset of
[1,12] must contain BOTH 4 and 5. -/
private theorem nine_large_denominators_include_four_five
    (A : List Nat) (hA : A.Nodup) (hA9 : A.length=9)
    (hbound : ∀ a∈A, 4≤a ∧ a≤12) :
    4∈A ∧ 5∈A := by
  constructor
  · apply Classical.byContradiction
    intro hnot4
    have hsub : A ⊆
        ((List.range 13).filter (fun a => decide (5≤a ∧ a≤12))) := by
      intro a ha
      have hbounda := hbound a ha
      have hneq : a≠4 := by
        intro hz
        subst a
        exact hnot4 ha
      have h5 : 5≤a := by omega
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (by omega),
        decide_eq_true ⟨h5,hbounda.2⟩⟩
    have hcard := List.Nodup.length_le_of_subset hA hsub
    have hlimit : ((List.range 13).filter
        (fun a => decide (5≤a ∧ a≤12))).length=8 := by decide
    omega
  · apply Classical.byContradiction
    intro hnot5
    have hsub : A ⊆
        ((List.range 13).filter (fun a =>
          decide (4≤a ∧ a≤12 ∧ a≠5))) := by
      intro a ha
      have hbounda := hbound a ha
      have hneq : a≠5 := by
        intro hz
        subst a
        exact hnot5 ha
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (by omega),
        decide_eq_true ⟨hbounda.1,hbounda.2,hneq⟩⟩
    have hcard := List.Nodup.length_le_of_subset hA hsub
    have hlimit : ((List.range 13).filter
        (fun a => decide (4≤a ∧ a≤12 ∧ a≠5))).length=8 := by decide
    omega

/-- A new UNCONDITIONAL size-nine Hall-neighborhood theorem:
for every positive integer N≤12, every integer x and
every nine distinct denominators A⊆[1,N], the complete
open 3N divisor neighborhood has at least nine distinct
integer vertices. No EightPointAPRigidity assumption.
At N=12, the arithmetic pair (4,5) beats the sharp
single-denominator equality case. -/
theorem nine_denominators_force_nine_neighbors_N_le_twelve
    (x N : Nat) (A B : List Nat)
    (hN : N≤12)
    (hA : A.Nodup) (hA9 : A.length=9)
    (hbound : ∀ a∈A, 0<a ∧ a≤N)
    (hcover : CoversAllDivNeighbors x N A B) :
    9≤B.length := by
  by_cases hsmall : N≤11
  · exact full_nine_denominators_force_nine_neighbors_small_N
      x N A B hsmall hA hA9 hbound hcover
  have hN12 : N=12 := by omega
  subst N
  by_cases hlarge : 9≤B.length
  · exact hlarge
  have hB8 : B.length≤8 := by omega
  have hmin : ∀ a∈A, 4≤a ∧ a≤12 := by
    intro a ha
    have hlower := eight_neighbor_forces_large_denominators
      x 12 A B hcover hB8
      (fun a ha => (hbound a ha).1) a ha
    exact ⟨by omega,(hbound a ha).2⟩
  obtain ⟨h4,h5⟩ :=
    nine_large_denominators_include_four_five A hA hA9 hmin
  have h9 := incompatible_companion_nine_degree
    x 12 4 5 A B hcover h4 h5
    (by decide) (by decide) (by decide) (by decide)
    (by decide)
  omega

#print axioms nine_denominators_force_nine_neighbors_N_le_twelve

end ThreeNWindow
