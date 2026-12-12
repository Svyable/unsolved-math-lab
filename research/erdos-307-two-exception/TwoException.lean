import CharacterCertificate

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Erdos307.TwoException

open Erdos307.SupportParity

/-- Exact upper rounding, at resolution 10^-15, for positive denominators. -/
def scale : Nat := 1000000000000000
def rounded (p : Nat) : Nat := (scale - 1) / p + 1
def escapeCutoff : Nat := 50000
def minimumLoss : Nat := 64695519608
def targetFloor : Nat := 1999999999900000
def primePrefix : List Nat := (forcedPrimes ++ optionalPrimes).take 1414

def totalBase (ps : List Nat) : Nat := (ps.map rounded).sum

/-- Each bad coordinate loses at least the same amount of reciprocal
capacity, whether its reason is compositeness or escape beyond the cutoff. -/
def lossGate : Bool :=
  primePrefix.all fun p =>
    decide (minimumLoss + max (rounded (p*p)) (rounded escapeCutoff) ≤ rounded p)

theorem prefix_size : primePrefix.length = 1414 := by decide +kernel
theorem base_checked : totalBase primePrefix = 2000190125364102 := by decide +kernel
theorem loss_checked : lossGate = true := by decide +kernel

theorem rounded_antitone {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    rounded q ≤ rounded p := by
  unfold rounded
  have h := Nat.div_le_div_left (a := scale - 1) hpq hp
  omega

/-- A slot is an actual denominator paired with its lower-ranked odd
prime. The exceptional bit is supplied by the global least-prime
packing adapter, which has to prove the stated square/escape condition. -/
structure RankedSlot where
  p : Nat
  q : Nat
  exceptional : Bool
  deriving DecidableEq, Repr

def penalty (s : RankedSlot) : Nat := if s.exceptional then minimumLoss else 0
def base (s : RankedSlot) : Nat := rounded s.p
def observed (s : RankedSlot) : Nat := rounded s.q

def GoodSlot (s : RankedSlot) : Prop :=
  0 < s.p ∧ s.p ≤ s.q ∧
  (s.exceptional = true → s.p*s.p ≤ s.q ∨ escapeCutoff ≤ s.q)

theorem slot_loss (s : RankedSlot) (hm : s.p ∈ primePrefix)
    (hs : GoodSlot s) : observed s + penalty s ≤ base s := by
  have h0 := rounded_antitone hs.1 hs.2.1
  cases hb : s.exceptional with
  | false => simpa [observed, base, penalty, hb] using h0
  | true =>
    have hg : minimumLoss + max (rounded (s.p*s.p)) (rounded escapeCutoff)
        ≤ rounded s.p := by
      have hgate : primePrefix.all (fun p =>
          decide (minimumLoss + max (rounded (p*p)) (rounded escapeCutoff) ≤ rounded p)) = true :=
        loss_checked
      exact of_decide_eq_true (List.all_eq_true.mp hgate s.p hm)
    have hx : rounded s.q ≤ max (rounded (s.p*s.p)) (rounded escapeCutoff) := by
      rcases hs.2.2 hb with hsq | hesc
      · exact Nat.le_trans (rounded_antitone (Nat.mul_pos hs.1 hs.1) hsq)
          (Nat.le_max_left _ _)
      · exact Nat.le_trans (rounded_antitone (by decide : 0 < escapeCutoff) hesc)
          (Nat.le_max_right _ _)
    simp only [observed, base, penalty, hb, ite_true]
    omega

def observedTotal (xs : List RankedSlot) : Nat := (xs.map observed).sum
def baseTotal (xs : List RankedSlot) : Nat := (xs.map base).sum
def exceptionCount (xs : List RankedSlot) : Nat := (xs.filter RankedSlot.exceptional).length

theorem loss_budget (xs : List RankedSlot)
    (h : ∀ s ∈ xs, observed s + penalty s ≤ base s) :
    observedTotal xs + minimumLoss * exceptionCount xs ≤ baseTotal xs := by
  induction xs with
  | nil => simp [observedTotal, baseTotal, exceptionCount]
  | cons s xs ih =>
    have hs := h s (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    cases hb : s.exceptional <;>
      simp [penalty, hb] at hs <;>
      simp [observedTotal, baseTotal, exceptionCount, hb, Nat.mul_succ] <;>
      unfold observedTotal baseTotal exceptionCount at ht <;> omega

/-- The exact numerical consequence for the next support size.
The global prime packing and reciprocal-identity transport must supply
the two indicated hypotheses; the arithmetic gate itself is closed. -/
theorem two_exceptions_of_budget (xs : List RankedSlot)
    (halign : xs.map RankedSlot.p = primePrefix)
    (hslots : ∀ s ∈ xs, GoodSlot s)
    (hmass : targetFloor ≤ observedTotal xs) :
    exceptionCount xs ≤ 2 := by
  have hmem (s : RankedSlot) (hs : s ∈ xs) : s.p ∈ primePrefix := by
    rw [← halign]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have hb := loss_budget xs (fun s hs => slot_loss s (hmem s hs) (hslots s hs))
  have hbase : baseTotal xs = totalBase primePrefix := by
    have h := congrArg (fun ps : List Nat => (ps.map rounded).sum) halign
    change (xs.map (fun s => rounded s.p)).sum = (primePrefix.map rounded).sum
    simpa only [List.map_map, Function.comp_def] using h
  rw [hbase, base_checked] at hb
  unfold targetFloor at hmass
  unfold minimumLoss at hb
  omega

/-- A rational bound M(2-4/D) > 2M-100000 is implied by D ≥ D10.
This closed arithmetic gate is used in the written localization. -/
theorem mass_margin_checked :
    4 * scale < 100000 * 100280245065 := by decide

/-- Exact residual equation after deleting two exceptional denominators.
A=mB-T_prefix, B=product of the remaining denominators. -/
def TailEquation (A B c x y : Int) : Prop :=
  A*x*y = B*(x+y)+c

def FactorEquation (A B c x y : Int) : Prop :=
  (A*x-B)*(A*y-B)=B*B+A*c

theorem expansion (A B x y : Int) :
    (A*x-B)*(A*y-B) = A*(A*x*y)-A*(B*(x+y))+B*B := by
  simp only [Int.mul_sub, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The two-variable residual is a one-divisor search; no prime
assumption enters this equivalence. -/
theorem tail_iff_factor (A B c x y : Int) (hA : A ≠ 0) :
    TailEquation A B c x y ↔ FactorEquation A B c x y := by
  unfold TailEquation FactorEquation
  constructor
  · intro h
    rw [expansion, h, Int.mul_add]
    omega
  · intro h
    rw [expansion] at h
    have he : A*(A*x*y) = A*(B*(x+y)+c) := by
      rw [Int.mul_add]
      omega
    exact Int.eq_of_mul_eq_mul_left hA he

theorem first_factor_pos {A B c x y : Int} (h : TailEquation A B c x y)
    (hB : 0 < B) (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) :
    0 < A*x-B := by
  have he : (A*x-B)*y = B*x+c := by
    unfold TailEquation at h
    rw [Int.sub_mul, h, Int.mul_add]
    omega
  have hpos := Int.mul_pos hB hx
  apply Classical.byContradiction
  intro hn
  have hnon : A*x-B ≤ 0 := by omega
  have hle := Int.mul_le_mul_of_nonneg_right hnon (Int.le_of_lt hy)
  rw [Int.zero_mul] at hle
  omega

/-- The smaller positive factor divides the exact constant and is at
most its square root (expressed without an analytic sqrt). -/
theorem factor_search_bound {A B c x y : Int}
    (h : TailEquation A B c x y) (hA : 0 < A) (hB : 0 < B)
    (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    0 < A*x-B ∧ (A*x-B) ∣ (B*B+A*c) ∧
      (A*x-B)*(A*x-B) ≤ B*B+A*c := by
  have hp := first_factor_pos h hB hc hx hy
  have hf := (tail_iff_factor A B c x y (by omega)).mp h
  unfold FactorEquation at hf
  have hle := Int.mul_le_mul_of_nonneg_left hxy (Int.le_of_lt hA)
  have huv : A*x-B ≤ A*y-B := by omega
  refine ⟨hp, ⟨A*y-B, hf.symm⟩, ?_⟩
  rw [← hf]
  exact Int.mul_le_mul_of_nonneg_left huv (Int.le_of_lt hp)

-- Exact positive two-tail control, including the nonzero defect.
example : TailEquation 1 2 4 3 10 ∧ FactorEquation 1 2 4 3 10 := by
  unfold TailEquation FactorEquation
  decide

-- Falsifier: A=0 makes the factor equation vacuous, so cancellation is essential.
example : FactorEquation 0 1 4 2 3 ∧ ¬ TailEquation 0 1 4 2 3 := by
  unfold TailEquation FactorEquation
  decide

-- Boundary: the two exceptional coordinates need not be distinct for the
-- abstract algebra. Coprimality and distinctness are external filters.
example : TailEquation 2 1 4 2 2 := by
  unfold TailEquation
  decide

#print axioms prefix_size
#print axioms base_checked
#print axioms loss_checked
#print axioms rounded_antitone
#print axioms slot_loss
#print axioms loss_budget
#print axioms two_exceptions_of_budget
#print axioms mass_margin_checked
#print axioms expansion
#print axioms tail_iff_factor
#print axioms first_factor_pos
#print axioms factor_search_bound

end Erdos307.TwoException
