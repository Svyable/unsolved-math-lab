/-
Forced-window functional: Lean spec (definition-first, spec only).

Status: INTERNAL RESEARCH SPEC, not a submission. The `def`s below are real,
computable, prelude-only Lean definitions (no imports at all) and elaborate
with plain `lean` in ~seconds. `theorem`s marked SPEC are stated, not proved
(`sorry`); each carries its verdict from `FORCED-WINDOW-FUNCTIONAL.md` in its
docstring. The `example`s marked PROVED are checked by `decide` with no axioms
beyond the kernel's. Trivial assemblies are proved, not sorried: only the
substantive premises are SPECs. (Prelude-only is deliberate: `import Init`
breaks instance resolution in this toolchain, and Mathlib is out of scope for
a definition pin; a Mathlib port is mechanical — Finset sums, Rat scaling.)

Objects pinned:
  (a) `windowDefect` — the forced-window functional (sup window deviation,
      v-scaled to stay integral). KILLED by the mean-spacing transfer
      (8b6283e): a randomly jittered lattice matches the whole
      window-variance curve, so no functional of pair-density /
      window-variance alone can force a bad window.
  (b) `fillingCost` — the transport cost F(B) = Σ |J(t)| (TRANSPORT-FLUX.md).
      KILLED as a contradiction route: DTC (7b9688f) bottles bulk capacity
      (seam cap (1/2+o(1))q vs (1/4-o(1))q injected, factor 2 the wrong way;
      generic bulk has Θ(q²) doubled classes), and the mean-spacing transfer
      kills it a second time (its required side is pair-law data the jittered
      lattice also satisfies). The definition itself survives as infrastructure.
  (c) `seamGap` — the middle-rigidity candidate (seam cap minus injected).
      KILLED: it is already positive on Singer sets (no ends, no saturation),
      so it cannot separate; and the deletion-star phenomenon shows no local
      counting invariant can bound the defect.
  (d) `triplePatterns` / `endpointTriplePatterns` — the triple-pattern measure.
      PINNED, NOT KILLED: it provably registers what pair statistics cannot
      see (PROVED separation below: two sets with identical η and different
      triple patterns). Its forcing link (ends + short coverage ⟹ nonvanishing
      ⟹ bad window) is OPEN — it is the coordinator's triple test, stated here
      as SPEC lemmas. WARNING (spec §d): pure triple counting is vacuous by
      ~m^(-3/2) (patterns ≫ forced triples at local scales); the forcing, if
      it exists, must be distributional (joint law / forbidden region), not a count.

Scale conventions in the finite defs: B is a sorted list of marks in [0, v),
v odd. `eta` is the cyclic defect of TRANSPORT-FLUX.md §1 (r_B(d) - 1).
-/

namespace ForcedWindow

/-- Boolean membership on naturals (prelude-only; `List.eraseDuplicates`
    needs Batteries, so dedup is done by hand). -/
def memNat : Nat → List Nat → Bool
  | _, [] => false
  | a, b :: t => if a = b then true else memNat a t

/-- Deduplicate a list of naturals, keeping the last occurrence order. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | a :: t => if memNat a t then dedupNat t else a :: dedupNat t

/-- Boolean membership on gap-pattern pairs. -/
def memPair : Nat × Nat → List (Nat × Nat) → Bool
  | _, [] => false
  | a, b :: t => if a = b then true else memPair a t

/-- Deduplicate a list of gap-pattern pairs. -/
def dedupPair : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | a :: t => if memPair a t then dedupPair t else a :: dedupPair t

/-- Positive differences of a finite mark list, deduplicated. -/
def diffs (B : List Nat) : List Nat :=
  dedupNat (B.flatMap (fun x =>
    (B.filter (fun y => decide (x < y))).map (fun y => y - x)))

/-- The cyclic defect η(d) = 1_{d ∈ Δ} + 1_{v-d ∈ Δ} - 1, for 1 ≤ d ≤ T. -/
def eta (B : List Nat) (v d : Nat) : Int :=
  (if memNat d (diffs B) then (1 : Int) else 0) +
    (if memNat (v - d) (diffs B) then (1 : Int) else 0) - 1

/-- The list η(1), …, η(T). -/
def etaList (B : List Nat) (v : Nat) : List Int :=
  (List.range ((v - 1) / 2)).map (fun j => eta B v (j + 1))

/-- Prefix flux J(t) = Σ_{j≤t} η(j). -/
def flux (B : List Nat) (v t : Nat) : Int :=
  ((List.range t).map (fun j => eta B v (j + 1))).sum

/-! ### (a) The forced-window functional -/

/-- Marks of B in the cyclic window [x, x + w), counted directly. -/
def windowCountCyclic (B : List Nat) (v x w : Nat) : Nat :=
  ((List.range w).filter (fun t => memNat ((x + t) % v) B)).length

/-- Deviation of one window from the uniform expectation, scaled by v to stay
    integral: |count * v - |B| * w|. The √|B| normalisation is commentary only. -/
def windowDevScaled (B : List Nat) (v x w : Nat) : Nat :=
  let c := windowCountCyclic B v x w
  let lhs := c * v
  let rhs := B.length * w
  if lhs ≥ rhs then lhs - rhs else rhs - lhs

/-- (a) The forced-window functional: sup scaled deviation over all cyclic
    windows (finite list of (x, w) pairs, folded with max). -/
def windowDefect (B : List Nat) (v : Nat) : Nat :=
  let pairs := (List.range v).flatMap (fun x => (List.range v).map (fun w => (x, w + 1)))
  pairs.foldl (fun acc p => max acc (windowDevScaled B v p.1 p.2)) 0

/-! ### (b) The transport / filling cost -/

/-- (b) F(B) = Σ_{t=1}^{T} |J(t)|, the earth-mover filling cost of the defect. -/
def fillingCost (B : List Nat) (v : Nat) : Int :=
  ((List.range ((v - 1) / 2)).map (fun t => (flux B v (t + 1)).natAbs)).sum

/-! ### (c) The middle-rigidity candidate -/

/-- (c) Seam-gap candidate: structural seam cap kL * kR minus injected count. -/
def seamGap (kL kR injected : Nat) : Int :=
  (kL * kR : Int) - (injected : Int)

/-! ### (d) The triple-pattern measure (the live definition) -/

/-- All triples x < y < z in B, as gap-patterns (y - x, z - y), deduplicated. -/
def triplePatterns (B : List Nat) (H : Nat) : List (Nat × Nat) :=
  dedupPair (B.flatMap (fun x => (B.filter (fun y => decide (x < y))).flatMap (fun y =>
    (B.filter (fun z => decide (y < z) && decide (z - x ≤ H))).map
      (fun z => (y - x, z - y)))))

/-- Number of local triples (with multiplicity), i.e. the raw triple count. -/
def tripleCount (B : List Nat) (H : Nat) : Nat :=
  (B.flatMap (fun x => (B.filter (fun y => decide (x < y))).flatMap (fun y =>
    B.filter (fun z => decide (y < z) && decide (z - x ≤ H))))).length

/-- (d) Endpoint-mixed triple patterns: (x - e, y - x) for e in the endpoint
    cluster E and x < y middle marks with y - e ≤ H, deduplicated. This is
    the joint pattern measure the triple test evaluates: its marginals are
    pair-law data, its joint law is not. -/
def endpointTriplePatterns (E B : List Nat) (H : Nat) : List (Nat × Nat) :=
  dedupPair (E.flatMap (fun e => (B.filter (fun x => decide (e < x))).flatMap (fun x =>
    (B.filter (fun y => decide (x < y) && decide (y - e ≤ H))).map
      (fun y => (x - e, y - x)))))

/-- (d) Endpoint-mixed triple count (with multiplicity): #{(e, x, y)}. -/
def endpointTripleCount (E B : List Nat) (H : Nat) : Nat :=
  (E.flatMap (fun e => (B.filter (fun x => decide (e < x))).flatMap (fun x =>
    B.filter (fun y => decide (x < y) && decide (y - e ≤ H))))).length

/-- Number of gap-patterns (d1, d2) with d1 + d2 ≤ H: the pattern capacity
    a counting forcing would have to exceed. -/
def tripleCapacity (H : Nat) : Nat :=
  H * (H + 1) / 2

/-! ### PROVED: the triple-pattern measure is not a function of pair data -/

/-- PROVED (by `decide`): B = [0,1,3] and B' = [0,2,3] on v = 7 have the
    same difference set {1,2,3}, hence identical η, but different realized
    gap-patterns {(1,2)} vs {(2,1)}. Pair-density and window-variance are
    functions of η alone, so they cannot see this difference; the triple
    pattern measure can. This is the finite witness that (d) lives on
    strictly finer statistics than (a) and (b). -/
example : etaList [0, 1, 3] 7 = etaList [0, 2, 3] 7 ∧
    triplePatterns [0, 1, 3] 6 ≠ triplePatterns [0, 2, 3] 6 := by
  decide

/-- PROVED (by `decide`): the Singer set {0,1,3} mod 7 has zero defect and
    zero filling cost, as TRANSPORT-FLUX.md §6 requires. -/
example : etaList [0, 1, 3] 7 = [0, 0, 0] ∧ fillingCost [0, 1, 3] 7 = 0 := by
  decide

/-- PROVED (by `decide`): the non-Singer Sidon set [0,1,2] mod 7 carries
    positive filling cost (its missing class d = 3 gives J = (0,0,-1)). -/
example : fillingCost [0, 1, 2] 7 = 1 := by decide

/-- PROVED (by `decide`): the seam gap is already 1 with zero injection
    (kL = kR = 1, injected = 0) — the finite witness that (c) cannot
    separate saturation: positivity of the gap is compatible with no ends
    and no forcing at all. -/
example : seamGap 1 1 0 = 1 := by decide

/-! ### PROVED assemblies (trivial logic/arithmetic; the content is in the SPEC premises) -/

/-- PROVED: if the cost forced by geometry exceeds the cost any repair can
    supply, the two bounds are jointly inconsistent — the comparison itself
    is one line of arithmetic. The open content is the two bounds (SPECs). -/
theorem transport_comparison (required permitted actual : Int)
    (hReq : required ≤ actual) (hPerm : actual ≤ permitted)
    (hGap : permitted < required) : False := by
  omega

/-- PROVED: if the seam gap vanished on every uniform bulk and were nonzero
    under the ends, uniform + ends would be jointly impossible. The open
    (in fact false) content is the first premise — see the `seamGap 1 1 0`
    example above. -/
theorem rigidity_assembly (kL kR injected : Nat)
    (uniform ends : Prop)
    (hU : uniform → seamGap kL kR injected = 0)
    (hE : ends → seamGap kL kR injected ≠ 0) :
    uniform → ends → False := by
  intro hu he
  exact hE he (hU hu)

/-! ### SPEC: required properties (stated, not proved) -/

/-- SPEC — KILLED (mean-spacing transfer, 8b6283e). The required forcing
    property for (a): endpoint clusters + short coverage force a window
    deviation above a fixed positive threshold. FALSE as stated: the randomly
    jittered lattice matches the whole window-variance curve exactly while
    satisfying the same pair law, so no such threshold follows from the
    hypotheses. Kept as the exact statement of what died. -/
theorem window_forced_SPEC (B : List Nat) (v : Nat)
    (HasEnds Covered : Prop) (threshold : Nat) (hT : 0 < threshold)
    (hE : HasEnds) (hC : Covered) :
    threshold ≤ windowDefect B v := by
  sorry

/-- SPEC — KILLED (DTC bulk-capacity bottle, 7b9688f; mean-spacing, 8b6283e).
    Lower bound side for (b): endpoint geometry forces F(B) ≥ required.
    The required side is pair-law data the jittered lattice also satisfies,
    and the upper side below does not apply in the saturation regime. -/
theorem fillingCost_lower_SPEC (B : List Nat) (v : Nat) (required : Int)
    (hEnds : True) :
    required ≤ fillingCost B v := by
  sorry

/-- SPEC — KILLED (Uniform Insertion-Cost Lemma open; DTC §4). Upper bound
    side for (b): every subcritical Singer repair supplies at most
    `permitted` filling cost. Open, and inapplicable at saturation (the
    repair is forced out of the subcritical regime there). -/
theorem fillingCost_upper_SPEC (B : List Nat) (v : Nat) (permitted : Int)
    (hRepair : True) :
    fillingCost B v ≤ permitted := by
  sorry

/-- SPEC — KILLED (Singer positivity; see the `seamGap 1 1 0` example).
    The premise the rigidity assembly would need: the seam gap vanishes
    on every uniform bulk. FALSE: it is already positive with zero
    injection, and the deletion-star phenomenon shows no local counting
    invariant of this form can bound the defect. -/
theorem seamGap_uniform_SPEC (kL kR injected : Nat)
    (uniform : Prop) (hU : uniform) :
    seamGap kL kR injected = 0 := by
  sorry

/-- SPEC — KILLED BY SCALE (counting version of (d)). The counting forcing
    for the triple test: endpoint-mixed triples outnumber gap-patterns, so
    two triples share a pattern, contradicting Sidon uniqueness (a pattern
    (d1, d2) pins its pair (e, x) via d1, hence occurs at most once).
    The inequality is the exact statement — and the scale estimate in the
    note kills it as a route: forced triples are ~H²/m^(3/2) against
    capacity ~H²/2 at local scales, short by ~m^(3/2). A triple forcing,
    if it exists, must be distributional, not a count. -/
theorem triple_counting_SPEC (E B : List Nat) (H : Nat)
    (HasEnds Covered UniformMiddle : Prop)
    (hE : HasEnds) (hC : Covered) (hU : UniformMiddle) :
    tripleCapacity H < endpointTripleCount E B H := by
  sorry

/-- SPEC — OPEN (the coordinator's triple test; distributional version of (d)).
    The shape of the live forcing claim: under ends + short coverage, the
    endpoint-triple joint pattern measure has a forced feature — some
    realized endpoint-mixed pattern satisfies a predicate `Forced` that the
    pair law does not predict. `Forced` is left abstract here on purpose:
    pinning its exact form (a forbidden region, an atom, a joint-law
    deviation) IS the triple test. The conclusion is an existential over
    the pinned pattern list, not a count. -/
theorem triple_forcing_SPEC (E B : List Nat) (H : Nat)
    (HasEnds Covered : Prop) (Forced : Nat × Nat → Prop)
    (hE : HasEnds) (hC : Covered) :
    ∃ p ∈ endpointTriplePatterns E B H, Forced p := by
  sorry

#print axioms transport_comparison
#print axioms rigidity_assembly
#print axioms window_forced_SPEC
#print axioms fillingCost_lower_SPEC
#print axioms fillingCost_upper_SPEC
#print axioms seamGap_uniform_SPEC
#print axioms triple_counting_SPEC
#print axioms triple_forcing_SPEC

end ForcedWindow
