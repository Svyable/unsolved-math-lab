import Window

namespace ThreeNWindow

/-- Computable AP fingerprint. Its distinct values are candidate
divisors a with a full three-multiple arithmetic progression inside B. -/
def SupportedStep (B : List Nat) (a : Nat) : Bool :=
  B.any (fun t => B.contains (t+a) && B.contains (t+2*a))

/-- The computable test agrees with the existential three-term AP
relation. No unbounded search oracle or unsound finite cutoff. -/
theorem supportedStep_iff (B : List Nat) (a : Nat) :
    SupportedStep B a = true ↔ HasThreeStep B a := by
  simp [SupportedStep, HasThreeStep,
    List.any_eq_true, Bool.and_eq_true]

/-- Finite fingerprint consisting of positive AP steps a<N. -/
def APFingerprint (N : Nat) (B : List Nat) : List Nat :=
  (List.range N).filter (fun a => 0 < a && SupportedStep B a)

/-- Any FULL matching neighborhood B for distinct denominators A<N
must support at least |A| different three-term AP steps.
This is a one-direction necessary condition, not an equivalence:
many AP-step lists do not cover all multiples in a 3N window. -/
theorem full_cover_implies_fingerprint_lower
    (x N : Nat) (A B : List Nat)
    (hA : A.Nodup)
    (hbound : ∀ a ∈ A, 0 < a ∧ a < N)
    (hcover : CoversAllDivNeighbors x N A B) :
    A.length ≤ (APFingerprint N B).length := by
  apply List.Nodup.length_le_of_subset hA
  intro a ha
  obtain ⟨hpos, hsmall⟩ := hbound a ha
  have hstep := cover_forces_three_step x N a A B
    hcover ha hpos hsmall
  have hsupport := (supportedStep_iff B a).mpr hstep
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hsmall, by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using
      (show (decide (0<a) = true ∧ SupportedStep B a = true)
        from ⟨decide_eq_true hpos, hsupport⟩)⟩

/-- A sharp finite FALSIFIER to the naive claim that eight
integer targets can support at most SEVEN different 3AP steps.
Here 8 targets support ALL steps 1,2,...,8 simultaneously.
It does not provide a counterexample to f3(9): covering all
multiples, not merely one AP per a, is still required. -/
def EightPointAPWitness : List Nat :=
  [0,2,4,5,8,9,10,16]

theorem eight_points_support_eight_steps :
    HasThreeStep EightPointAPWitness 1 ∧
    HasThreeStep EightPointAPWitness 2 ∧
    HasThreeStep EightPointAPWitness 3 ∧
    HasThreeStep EightPointAPWitness 4 ∧
    HasThreeStep EightPointAPWitness 5 ∧
    HasThreeStep EightPointAPWitness 6 ∧
    HasThreeStep EightPointAPWitness 7 ∧
    HasThreeStep EightPointAPWitness 8 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨8,by decide,by decide,by decide⟩
  · exact ⟨0,by decide,by decide,by decide⟩
  · exact ⟨2,by decide,by decide,by decide⟩
  · exact ⟨0,by decide,by decide,by decide⟩
  · exact ⟨0,by decide,by decide,by decide⟩
  · exact ⟨4,by decide,by decide,by decide⟩
  · exact ⟨2,by decide,by decide,by decide⟩
  · exact ⟨0,by decide,by decide,by decide⟩

/-- Kernel-computed AP fingerprint of the saturation witness,
using N=9 to examine steps strictly below 9. -/
theorem exact_eight_point_fingerprint :
    (APFingerprint 9 EightPointAPWitness).length = 8 := by decide

#print axioms supportedStep_iff
#print axioms full_cover_implies_fingerprint_lower
#print axioms eight_points_support_eight_steps
#print axioms exact_eight_point_fingerprint

end ThreeNWindow

namespace ThreeNWindow

/-- The eight-step witness is NOT a full divisor neighborhood:
a=1 requires every integer of the open 3N window, not merely
one AP of step 1. This is an exact non-equivalence falsifier. -/
theorem ap_fingerprint_not_sufficient :
    ¬ CoversAllDivNeighbors 0 9
      [1,2,3,4,5,6,7,8] EightPointAPWitness := by
  intro h
  have h1 : DivNeighbor 0 9 1 1 :=
    ⟨⟨by decide,by decide⟩,by decide⟩
  have hmem := h 1 (by decide) 1 h1
  exact (by decide : 1 ∉ EightPointAPWitness) hmem

/-- A new explicit finite combinatorial *research target*:
every duplicate-free eight-point set should have at most
eight distinct 3AP positive steps below a given N.
This is NOT proved for arbitrary N. A stronger proposed bound
seven is disproved by EightPointAPWitness. -/
def EightPointAPRigidity (N : Nat) : Prop :=
  ∀ B : List Nat, B.Nodup → B.length ≤ 8 →
    (APFingerprint N B).length ≤ 8

/-- The exact conditional flip lemma: an eight-target full
divisibility neighborhood cannot serve nine distinct denominators
all strictly below N, provided the corresponding eight-point
AP rigidity statement holds. The main f3(9) target additionally
requires dealing with a=N and proving rigidity uniformly. -/
theorem nine_small_denominators_force_nine_targets
    (x N : Nat)
    (hAP : EightPointAPRigidity N)
    (A B : List Nat)
    (hA : A.Nodup) (hA9 : A.length = 9)
    (hden : ∀ a ∈ A, 0 < a ∧ a < N)
    (hB : B.Nodup) (hB8 : B.length ≤ 8) :
    ¬ CoversAllDivNeighbors x N A B := by
  intro hc
  have hlow := full_cover_implies_fingerprint_lower
    x N A B hA hden hc
  have hhigh := hAP B hB hB8
  omega

/-- The bound seven would be false already at N=9. -/
theorem rigidity_seven_falsifier :
    ¬ (∀ B : List Nat, B.Nodup → B.length ≤ 8 →
      (APFingerprint 9 B).length ≤ 7) := by
  intro h
  have hn : EightPointAPWitness.Nodup := by decide
  have hl : EightPointAPWitness.length ≤ 8 := by decide
  have hh := h EightPointAPWitness hn hl
  rw [exact_eight_point_fingerprint] at hh
  omega

#print axioms ap_fingerprint_not_sufficient
#print axioms nine_small_denominators_force_nine_targets
#print axioms rigidity_seven_falsifier

end ThreeNWindow

namespace ThreeNWindow

/-- Version of the AP-support bridge retaining the one exceptional
largest-denominator boundary: three consecutive multiples are
present whenever a<N OR the interval start x has nonzero residue
mod a. The former is automatic for all but at most one a in A. -/
theorem cover_forces_three_step_general
    (x N a : Nat) (A B : List Nat)
    (hcover : CoversAllDivNeighbors x N A B)
    (ha : a ∈ A) (hapos : 0 < a) (haN : a ≤ N)
    (hgood : a < N ∨ 0 < x%a) :
    HasThreeStep B a := by
  let t := NextMultiple x a 1
  have ht1 : t ∈ B :=
    hcover a ha t
      (two_consecutive_multiples x N a 1 hapos haN
        (by omega) (by omega))
  have ht2 : t+a = NextMultiple x a 2 := by
    dsimp [t, NextMultiple]
    simp only [Nat.add_mul]
    omega
  have ht3 : t+2*a = NextMultiple x a 3 := by
    dsimp [t, NextMultiple]
    simp only [Nat.add_mul]
    omega
  have hwin3 :=
    (third_multiple_boundary_iff x N a hapos haN).mpr hgood
  have hd3 : a ∣ NextMultiple x a 3 := by
    unfold NextMultiple
    exact Nat.dvd_mul_left a (x/a+3)
  refine ⟨t,ht1,?_,?_⟩
  · rw [ht2]
    exact hcover a ha _
      (two_consecutive_multiples x N a 2 hapos haN
        (by omega) (by omega))
  · rw [ht3]
    exact hcover a ha _ ⟨hwin3,hd3⟩

/-- If the interval start is NOT divisible by N, then every
a≤N has three canonical multiples. Thus the unproved
eight-point AP rigidity bound, if established uniformly, would
rule out a nine-set with only eight distinct neighbors in this
NONEXCEPTIONAL real-interval subcase (here x is integer). -/
theorem nine_full_denominators_nonboundary
    (x N : Nat) (_hN : 0 < N) (hx : 0 < x%N)
    (hAP : EightPointAPRigidity (N+1))
    (A B : List Nat)
    (hA : A.Nodup) (hA9 : A.length=9)
    (hden : ∀ a ∈ A, 0<a ∧ a≤N)
    (hB : B.Nodup) (hB8 : B.length≤8) :
    ¬ CoversAllDivNeighbors x N A B := by
  intro hc
  have hsub : ∀ a ∈ A, a ∈ APFingerprint (N+1) B := by
    intro a ha
    obtain ⟨ha0,haN⟩ := hden a ha
    have hgood : a<N ∨ 0<x%a := by
      by_cases hlt : a<N
      · exact Or.inl hlt
      · have heq : a=N := by omega
        subst a
        exact Or.inr hx
    have hstep := cover_forces_three_step_general x N a A B
      hc ha ha0 haN hgood
    have hyes := (supportedStep_iff B a).mpr hstep
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using
      (show decide (0<a)=true ∧ SupportedStep B a=true
        from ⟨decide_eq_true ha0,hyes⟩)
  have hlow : 9 ≤ (APFingerprint (N+1) B).length := by
    rw [←hA9]
    exact List.Nodup.length_le_of_subset hA hsub
  have hhigh := hAP B hB hB8
  omega

#print axioms cover_forces_three_step_general
#print axioms nine_full_denominators_nonboundary
end ThreeNWindow
