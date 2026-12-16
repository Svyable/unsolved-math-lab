/-
# ProofZetaToy — Lean spec (SPEC, not proved unless marked)

Front 3, Definition-First Bridge program. Sven's toy (Dec 10, 06:36 CT),
formalized. Status of every claim: SPEC unless marked PROVED. The `sorry`s
below are the spec's stated lemmas, in the DEFINITION-ZERO T5 pattern:
definitions exact, lemmas stated, proofs deferred. Nothing here is a
submission; this is definition/spec work, labeled as such.

## The object (Sven's definition)

Bridge problem B(z): the orbits of `z` and `6z+1` under the Collatz map `T`
eventually meet. An *affine family* is a residue class (progression) of `z`
on which the meeting is proved by an exact affine identity
`T^i(z) = T^j(6z+1)` holding for the WHOLE class. Count the FIRST meeting
on each disjoint progression (common-tail padding excluded: one count per
class, at its first meeting). The finite zeta-style sum is

  S = Σ_{covered classes c} 2^{-d(c)},   d(c) = first-meeting depth,

a coverage certificate, not a locator.

## The miniature (same structure as Sven's 106-bridge search, smaller scale)

Sven's instance: 123 disjoint affine families, 124 declarations,
259 / 65,536 = 2^16 classes covered at this depth.
Miniature (proof_zeta_toy.py): classes mod 2^10, depths i ≤ 10:
66 / 1024 covered; depth histogram {13:16, 15:16, 17:12, 19:12, 21:10};
S = 2685/1048576. All 214 identities found satisfy j = i+1 (clock).

## Fingerprints (what the object must DO — DZ discipline)

  PZ1  S certifies exactly the covered count / depth histogram.
  PZ2  S is blind to location: it is a function of the depth multiset only.
  PZ3  CLOCK: every affine identity has j = i+1 (equal slopes force equal
       powers of 2, hence equal step counts). The search space is equal-clock
       only unless the representation or the pair changes.
  PZ4  The shape/intercept residual is vacuous: at fixed depth the parity
       vector IS the class, so "shape matches, intercept fails" never occurs.
  PZ5  The residual that points is the PROBE residual: the clock status of
       a class representative's first numeric meeting (on-clock = "one
       intercept away", with an explicit branch to deepen; off-clock = no
       branch, residual silent, NOT proven uncoverable).
  PZ6  ESCAPE: S inherits the zeta's blindness to escape. A class whose
       orbits never meet contributes 0, exactly like a class coverable
       deeper. The paired escape detector (a separation certificate) is an
       open construction, not claimed here.

## T-CIRC check

No admissibility clause restates what is to be proved. `firstMeeting`
is computed from the identities, not assumed; the lemmas below state
what the sum certifies and what it cannot. The spec does not prove any
bridge meeting; it specifies the counting function.
-/

/-- The Collatz map. -/
def collatzT (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else (3 * n + 1) / 2

/-- An affine map `z ↦ slope * z + const` over ℚ. -/
structure AffineMap where
  slope : Rat
  const : Rat
deriving DecidableEq, BEq, Repr

/-- Apply one `T`-step on a fixed parity branch: `odd = true` is the
`(3x+1)/2` branch, `false` the `x/2` branch. -/
def stepMap (odd : Bool) (m : AffineMap) : AffineMap :=
  if odd then
    ⟨(3 * m.slope) / 2, (3 * m.const + 1) / 2⟩
  else
    ⟨m.slope / 2, m.const / 2⟩

/-- The affine map of `T` iterated along a parity vector `v`,
starting from the identity map. -/
def orbitMap (v : List Bool) : AffineMap :=
  v.foldl (fun m odd => stepMap odd m) ⟨1, 0⟩

/-- The affine map of the `z`-orbit along parity vector `v`. -/
def zMap (v : List Bool) : AffineMap := orbitMap v

/-- The affine map of the `(6z+1)`-orbit along parity vector `w`. -/
def wMap (w : List Bool) : AffineMap :=
  w.foldl (fun m odd => stepMap odd m) ⟨6, 1⟩

/-- The parity vector of the orbit of `start` over `steps` steps. -/
def parityVec (start : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => (start % 2 == 1) :: parityVec (collatzT start) n

/-- Does the identity `T^i(z) = T^j(6z+1)` hold on the whole class of `r`
(mod `2^m`)? I.e. do the two affine maps agree? -/
def meetsAt (r i j : Nat) : Bool :=
  zMap (parityVec r i) == wMap (parityVec (6 * r + 1) j)

/-- Candidate step-pairs `(i, j)` with `i + j = d`, ordered by `d` then `i`.
This is the order in which "first meeting" is searched. -/
def pairsByDepth (D : Nat) : List (Nat × Nat) :=
  (List.range (2 * D + 1)).flatMap fun d =>
    (List.range (d + 1)).filterMap fun i =>
      if i ≤ D ∧ d - i ≤ D + 1 then some (i, d - i) else none

/-- First-meeting depth `d = i + j` of class `r` (mod `2^m`), if any
identity covers it within the depth bound `D`. `none` = uncovered at
this depth. One count per class, at its first meeting: common-tail
padding is excluded by construction (each class counted once). -/
def firstMeeting (D : Nat) (r : Nat) : Option Nat :=
  (pairsByDepth D).find? (fun p => meetsAt r p.1 p.2) |>.map (fun p => p.1 + p.2)

/-- The finite zeta-style sum over classes mod `2^m`:
`S = Σ_{covered c} 2^{-d(c)}`. -/
def coverageSum (m D : Nat) : Rat :=
  ((List.range (2 ^ m)).filterMap fun r =>
    (firstMeeting D r).map fun d => (1 : Rat) / 2 ^ d).sum

/-- The plain coverage count (weight 1). -/
def coverageCount (m D : Nat) : Nat :=
  ((List.range (2 ^ m)).filter (fun r => (firstMeeting D r).isSome)).length

/-- Clock status of a probe meeting: the first numeric meeting of the
representative's two orbits, classified by whether the two affine slopes
match (on-clock) or not (off-clock). -/
inductive ClockStatus where
  | onClock
  | offClock
  | noMeeting
deriving DecidableEq, BEq, Repr

/-- Number of classes mod `2^m` whose first meeting is at depth exactly `d`. -/
def countAtDepth (m D d : Nat) : Nat :=
  ((List.range (2 ^ m)).filter (fun r => firstMeeting D r == some d)).length

/-! ### Stated lemmas (SPEC — `sorry`, proofs deferred) -/

/-- PZ3 (CLOCK). Every affine identity is on-clock: if the `z`-orbit map
along `v` equals the `(6z+1)`-orbit map along `w`, then `w.length =
v.length + 1`. Proof idea: equal slopes give `3^a / 2^i = 6 * 3^b / 2^j`,
hence `2^(j-i-1) = 3^(b-a+1)`, hence both sides are 1.
Evidence: all 214 identities in the miniature satisfy `j = i+1`. -/
theorem clock_lemma (v w : List Bool) (h : zMap v = wMap w) :
    w.length = v.length + 1 := by
  sorry

/-- PZ1 (COVERAGE CERTIFICATE). The sum is exactly the depth histogram:
`S = Σ_d N_d · 2^{-d}` where `N_d` is the number of classes whose first
meeting is at depth `d`. It certifies the histogram — and, by PZ2, nothing
more. Miniature: `{13:16, 15:16, 17:12, 19:12, 21:10}`, `S = 2685/1048576`. -/
theorem coverage_cert (m D : Nat) :
    coverageSum m D =
      ((List.range (2 * D + 1)).map fun d =>
        (countAtDepth m D d : Rat) * (1 / 2 ^ d)).sum := by
  sorry

/-- PZ2 (BLINDNESS). The sum depends only on the multiset of first-meeting
depths: any two class lists with the same depth multiset give the same
sum, whatever the uncovered classes are. Hence no procedure taking only
`S` as input can locate an uncovered class. -/
theorem blindness (m D : Nat) (l₁ l₂ : List Nat)
    (h : l₁.map (firstMeeting D) = l₂.map (firstMeeting D)) :
    (l₁.filterMap fun r => (firstMeeting D r).map fun d => (1 : Rat) / 2 ^ d).sum =
    (l₂.filterMap fun r => (firstMeeting D r).map fun d => (1 : Rat) / 2 ^ d).sum := by
  sorry

/-- PZ4 (SHAPE VACUITY). At fixed depth the parity-vector pair IS the
class: if class `r`'s parity pair at depth `i` matches an identity's
pair, then `r` is covered at depth `≤ i`. So there is no
"shape matches, intercept fails" residual at fixed depth.
Evidence: `ob(c) = -1` for all 958 uncovered classes in the miniature. -/
theorem shape_vacuous (D r i j : Nat) (hi : i ≤ D) (hj : j ≤ D + 1)
    (h : meetsAt r i j = true) :
    (firstMeeting D r).isSome = true := by
  sorry

/-- PZ6 (ESCAPE BLINDNESS). A class with no meeting at any depth
contributes exactly as much to the sum as a class coverable deeper:
nothing. The sum cannot distinguish them. (The paired escape detector
— a separation certificate — is an open construction.) -/
theorem escape_blindness (m D : Nat) (r : Nat)
    (h : ∀ i j, meetsAt r i j = false) :
    (firstMeeting D r).isNone = true := by
  sorry
