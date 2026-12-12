import FangMomentLadder

/-!
# Multiscale moment envelope for global missing weight

Builds on the merged finite moment ladder (PR #66, 4e79af41).
Combines independently valid missing-multiple certificates by taking a
pointwise maximum of their lower bounds on GLOBAL missing prefix counts.
An exact discrete layer-cake identity then converts the entire envelope
to triangular missing weight, without double-counting distances.

This is a finite theorem for arbitrary lists of marks. It does not
establish the existence of useful certificates in the saturation profile,
an improved asymptotic coefficient, or inverse completeness.
-/
namespace FangMultiscale

open FangOwnership FangMomentLadder

set_option maxHeartbeats 4000000

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | H+1 => prefixSum f H + f H

theorem prefixSum_mono (f g : Nat → Nat) (H : Nat)
    (h : ∀ B, B < H → f B ≤ g B) :
    prefixSum f H ≤ prefixSum g H := by
  induction H with
  | zero => exact Nat.le_refl 0
  | succ H ih =>
    exact Nat.add_le_add (ih (fun B hB => h B (by omega))) (h H (by omega))

def triangular (A : List Nat) (H : Nat) : Nat :=
  missingWeight A H (fun d => H-d)

private theorem raise_weights (xs : List Nat) (H : Nat)
    (h : ∀ d ∈ xs, d ≤ H) :
    (xs.map (fun d => H+1-d)).sum =
      (xs.map (fun d => H-d)).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    have hd : d ≤ H := h d (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem triangular_succ (A : List Nat) (H : Nat) :
    triangular A (H+1) = triangular A H + (holes A H).length := by
  unfold triangular missingWeight
  rw [holes_succ, List.map_append, List.sum_append]
  have h := raise_weights (holes A H) H (fun d hd => (holes_mem.mp hd).2.1)
  rw [h]
  by_cases hz : multiplicity A (H+1) = 0 <;> simp [hz]

/-- Exact layer cake: a missing distance d is charged once for every
cutoff B with d ≤ B < H. -/
theorem triangular_eq_prefixSum (A : List Nat) (H : Nat) :
    triangular A H = prefixSum (fun B => (holes A B).length) H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [triangular_succ, ih]
    rfl

/-- Any simultaneously valid prefix lower bounds can be added in the
layer-cake representation, not as overlapping raw hole counts. -/
theorem triangular_of_prefixBounds (A : List Nat) (H : Nat) (f : Nat → Nat)
    (h : ∀ B, B < H → f B ≤ (holes A B).length) :
    prefixSum f H ≤ triangular A H := by
  rw [triangular_eq_prefixSum]
  exact prefixSum_mono _ _ H h

/-- Scan candidate certified hole counts in descending order.
At candidate r+1, the strict moment inequality certifies at least r+1
holes. This finite algorithm can return zero; no positivity is assumed. -/
def searchCount (q B budget m : Nat) : Nat → Nat
  | 0 => 0
  | r+1 =>
    if budget < ladder q (B+1) (m-r) then r+1
    else searchCount q B budget m r

def certifiedCount (q B : Nat) (hs : List Nat) : Nat :=
  searchCount q B (q*q*squares hs) hs.length hs.length

theorem searchCount_sound (A : List Nat) (B q : Nat) (hs : List Nat)
    (hq : 0 < q) (hm : MissingMultiples A q hs) (n : Nat) :
    searchCount q B (q*q*squares hs) hs.length n ≤ (holes A B).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    unfold searchCount
    split
    · have hr := small_moment_forces_holes A B q r hs hq hm (by assumption)
      omega
    · exact ih

theorem certifiedCount_sound (A : List Nat) (B q : Nat) (hs : List Nat)
    (hq : 0 < q) (hm : MissingMultiples A q hs) :
    certifiedCount q B hs ≤ (holes A B).length :=
  searchCount_sound A B q hs hq hm hs.length

structure Certificate where
  q : Nat
  indices : List Nat
  deriving DecidableEq

def Certificate.Valid (A : List Nat) (c : Certificate) : Prop :=
  0 < c.q ∧ MissingMultiples A c.q c.indices

/-- Pointwise best certified lower bound over a finite modulus portfolio. -/
def envelope (B : Nat) : List Certificate → Nat
  | [] => 0
  | c::cs => max (certifiedCount c.q B c.indices) (envelope B cs)

theorem envelope_sound (A : List Nat) (B : Nat) (cs : List Certificate)
    (h : ∀ c ∈ cs, c.Valid A) :
    envelope B cs ≤ (holes A B).length := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have hc := h c (by simp)
    have h1 := certifiedCount_sound A B c.q c.indices hc.1 hc.2
    have h2 := ih (fun e he => h e (by simp [he]))
    change max (certifiedCount c.q B c.indices) (envelope B cs) ≤ _
    omega

theorem envelope_dominates (B : Nat) (cs : List Certificate)
    (c : Certificate) (hc : c ∈ cs) :
    certifiedCount c.q B c.indices ≤ envelope B cs := by
  induction cs with
  | nil => simp at hc
  | cons e es ih =>
    change certifiedCount c.q B c.indices ≤
      max (certifiedCount e.q B e.indices) (envelope B es)
    rcases List.mem_cons.mp hc with he | ht
    · subst e
      omega
    · have h := ih ht
      omega

/-- The combined finite D-gap certificate. Divide by H² for the
boxcar-autocorrelation normalization when H > 0. -/
theorem moment_envelope_gap (A : List Nat) (H : Nat) (cs : List Certificate)
    (h : ∀ c ∈ cs, c.Valid A) :
    prefixSum (fun B => envelope B cs) H ≤ triangular A H :=
  triangular_of_prefixBounds A H _ (fun B _ => envelope_sound A B cs h)

theorem envelope_dominates_single (H : Nat) (cs : List Certificate)
    (c : Certificate) (hc : c ∈ cs) :
    prefixSum (fun B => certifiedCount c.q B c.indices) H ≤
      prefixSum (fun B => envelope B cs) H :=
  prefixSum_mono _ _ H (fun B _ => envelope_dominates B cs c hc)

/-! An exact strict improvement, on a genuine four-mark Sidon example.
The two independent certificates trade which modulus is stronger at a
cutoff. The combined lower bound is 5, either alone gives 4, and every
single-cutoff rectangle gives at most 4. True triangular weight is 7. -/

def marks : List Nat := [1,2,6,8]
def cert1 : Certificate := ⟨1,[3,8,9,10]⟩
def cert3 : Certificate := ⟨3,[1,3,4,5]⟩
def portfolio : List Certificate := [cert1,cert3]

theorem example_sidon : sidon marks = true := by decide

theorem example_cert1 : cert1.Valid marks := by
  constructor
  · decide
  constructor
  · decide
  · intro h hh
    change h ∈ [3,8,9,10] at hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with hh | hh | hh | hh <;> subst h <;> decide

theorem example_cert3 : cert3.Valid marks := by
  constructor
  · decide
  constructor
  · decide
  · intro h hh
    change h ∈ [1,3,4,5] at hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with hh | hh | hh | hh <;> subst h <;> decide

theorem example_portfolio_valid : ∀ c ∈ portfolio, c.Valid marks := by
  intro c hc
  change c ∈ [cert1,cert3] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | hc <;> subst c
  · exact example_cert1
  · exact example_cert3

theorem example_strict_gain :
    prefixSum (fun B => certifiedCount cert1.q B cert1.indices) 9 = 4 ∧
    prefixSum (fun B => certifiedCount cert3.q B cert3.indices) 9 = 4 ∧
    prefixSum (fun B => envelope B portfolio) 9 = 5 ∧
    ((List.range 9).map (fun B => envelope B portfolio * (9-B))).all
      (fun n => decide (n ≤ 4)) = true ∧
    triangular marks 9 = 7 := by decide

theorem example_gap_certified : 5 ≤ triangular marks 9 := by
  have h := moment_envelope_gap marks 9 portfolio example_portfolio_valid
  rw [example_strict_gain.2.2.1] at h
  exact h

end FangMultiscale

#print axioms FangMultiscale.prefixSum_mono
#print axioms FangMultiscale.triangular_succ
#print axioms FangMultiscale.triangular_eq_prefixSum
#print axioms FangMultiscale.triangular_of_prefixBounds
#print axioms FangMultiscale.searchCount_sound
#print axioms FangMultiscale.certifiedCount_sound
#print axioms FangMultiscale.envelope_sound
#print axioms FangMultiscale.envelope_dominates
#print axioms FangMultiscale.moment_envelope_gap
#print axioms FangMultiscale.envelope_dominates_single
#print axioms FangMultiscale.example_sidon
#print axioms FangMultiscale.example_cert1
#print axioms FangMultiscale.example_cert3
#print axioms FangMultiscale.example_portfolio_valid
#print axioms FangMultiscale.example_strict_gain
#print axioms FangMultiscale.example_gap_certified
