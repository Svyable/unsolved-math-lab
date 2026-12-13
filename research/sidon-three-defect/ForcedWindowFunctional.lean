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
      KILLED AS A STANDALONE CANDIDATE by Sven's Dec 10, 06:51 constraint
      (see §(e)): it lives at a single scale H and ignores ownership, so it
      cannot reach the multiscale-rigidity gate. It survives as a COMPONENT
      of (e): the pattern (x - e, y - x) is now the label of a ledger entry,
      with the owner map and the dyadic scale attached. Its separation
      witness (PROVED below) still stands; its forcing claim is superseded.
  (e) `multiscaleLedger` / `overlapTriples` — the multiscale ownership
      ledger. PINNED, NOT KILLED: built on triples + ownership + scale
      diffusion (Sven, Dec 10, 06:51). Its total is FORCED (the exact
      inequality 2738E + 1369d² ≥ n², §1 of COMPARABLE-SCALE-OWNERSHIP.md;
      the scalar step is already Lean-proved in OwnershipEscapeScalar.lean,
      24d3042 — cited, not duplicated). The rigidity link (ledger ⟹ bad
      window) is OPEN — the coordinator's multiscale-rigidity argument,
      stated here as SPECs. The remaining mathematical step is arithmetic
      (a forbidden configuration among overlap labels), not capacity:
      pure capacity cannot finish (4225d18 §4).

Additional kill reasons recorded Dec 10, 06:51 (see FORCED-WINDOW-FUNCTIONAL.md §7):
  - the pair-marginal sign test is EXHAUSTED (806fcb7 §1): F(t) = -U(t-1)/2,
    missing-distance density U(t-1)dt ≥ 0 everywhere — no sign flip in the
    pair marginal can produce the contradiction. This kills any sign-based
    variant of (b) a fourth time.
  - the middle must have vanishing normalized variance at EVERY admissible
    intermediate scale (458e80c §2: V_M(H) = o(mH)); a single-scale variance
    functional vanishes on saturators. This kills (a) a second time, at
    every scale at once.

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

/-! ### (d) The triple-pattern measure (SUPERSEDED as a standalone candidate)

KILLED as a standalone candidate by Sven's Dec 10, 06:51 constraint: it
lives at a single scale H and ignores ownership, so it cannot reach the
multiscale-rigidity gate. It survives as a component of (e) below: the
pattern (x - e, y - x) is the label of a ledger entry, with the owner map
and the dyadic scale attached. The separation witness below still stands. -/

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

/-! ### (e) The multiscale ownership ledger (the live definition)

Setup (finite, exact; OWNERSHIP-ESCAPE-DICHOTOMY.md §2, 806fcb7, and
COMPARABLE-SCALE-OWNERSHIP.md §1–§3, 4225d18). `A` is a linear Sidon set in
[0, N); `L` and `R` are the endpoint offset lists (left marks as-is, right
marks reflected: R = (N - 1) - E_R). The half-unit shift of the notes (offsets
made strictly positive) is rendered here as a +1 shift in the shell
predicate: a mark x sits in dyadic shell j iff 2^j ≤ x + 1 < 2^(j+1), so
every mark is in exactly one shell, including offset 0.

  I = Δ(L) ∪ Δ(R)      (internal positive differences, disjoint by Sidon)
  C = {1 + x + y}      (seam complements; cross-sum map injective)
  Esc = C \ I          (seam distances not owned internally)

The ledger records, per dyadic shell j of the seam distance, how many
escaped seam distances have a bulk owner (e_j) and how many are unowned
(u_j). Each entry is a triple with ownership: an owned entry (c, owner)
is the endpoint-triple (a, x, y) of (d) PLUS the owner map o_A(c) = (x, y)
PLUS the scale j. The overlap ledger is the same data in packing form:
P_L = E_L + B and P_R = E_R + B - N, whose intersection is in exact
bijection with owned escaped seam distances, labelled by (a, b, x, y).
-/

/-- (e) Internal positive differences of the two endpoint strips, unioned. -/
def internalDiffs (L R : List Nat) : List Nat :=
  dedupNat (diffs L ++ diffs R)

/-- (e) Seam complements {1 + x + y : x ∈ L, y ∈ R}, deduplicated. -/
def seamSums (L R : List Nat) : List Nat :=
  dedupNat (L.flatMap (fun x => R.map (fun y => 1 + x + y)))

/-- (e) Esc = C \ I: seam distances not owned internally. -/
def escSet (L R : List Nat) : List Nat :=
  (seamSums L R).filter (fun c => !memNat c (internalDiffs L R))

/-- (e) |Esc|, the escaped seam count. -/
def escCount (L R : List Nat) : Nat :=
  (escSet L R).length

/-- (e) Matched distances: |I ∩ C|, the internal differences that also
    occur as seam sums. The comparable-scale bound caps this by 9nK. -/
def matchCount (L R : List Nat) : Nat :=
  ((internalDiffs L R).filter (fun c => memNat c (seamSums L R))).length

/-- (e) Marks of S in dyadic shell j (half-unit-shifted: 2^j ≤ x + 1 < 2^(j+1)). -/
def markShell (S : List Nat) (j : Nat) : Nat :=
  (S.filter (fun x => decide (2 ^ j ≤ x + 1) && decide (x + 1 < 2 ^ (j + 1)))).length

/-- (e) K = max shell mass over both strips and shells j ≤ J (the note's K,
    with the shell index made finite). -/
def maxShell (L R : List Nat) (J : Nat) : Nat :=
  ((List.range (J + 1)).map (fun j => max (markShell L j) (markShell R j))).foldl max 0

/-- (e) The owner map: the first pair (x, y) in A with x < y and y - x = d,
    or `none` if d is not realized. Sidon uniqueness makes the first pair
    the only pair; the def does not assume it. -/
def ownerPair (A : List Nat) (d : Nat) : Option (Nat × Nat) :=
  (A.flatMap (fun x =>
    (A.filter (fun y => decide (x < y) && decide (y - x = d))).map (fun y => (x, y)))).head?

/-- (e) Owned escaped seam distances in dyadic shell j of the seam distance
    ([2^j, 2^(j+1))): the e_j of the ledger. -/
def escOwnedAt (A L R : List Nat) (j : Nat) : Nat :=
  ((escSet L R).filter (fun c =>
    decide (2 ^ j ≤ c) && decide (c < 2 ^ (j + 1)) && (ownerPair A c).isSome)).length

/-- (e) Unowned escaped seam distances in dyadic shell j: the u_j. -/
def escUnownedAt (A L R : List Nat) (j : Nat) : Nat :=
  ((escSet L R).filter (fun c =>
    decide (2 ^ j ≤ c) && decide (c < 2 ^ (j + 1)) && (ownerPair A c).isNone)).length

/-- (e) The multiscale ownership ledger: the list of (e_j, u_j) over
    dyadic shells j = 0..J. Triples + ownership + scale diffusion in one
    object: each owned entry is a labelled endpoint-triple at a scale. -/
def multiscaleLedger (A L R : List Nat) (J : Nat) : List (Nat × Nat) :=
  (List.range (J + 1)).map (fun j => (escOwnedAt A L R j, escUnownedAt A L R j))

/-- (e) The overlap ledger: quadruples (a, b, x, y) with a ∈ E_L, b ∈ E_R,
    x, y ∈ B, and x + a + N = y + b — i.e. the intersection P_L ∩ P_R in
    packing form (x + a = y + b - N), each entry labelled by its endpoint
    marks and its owner pair. The realized seam distance is y - x = N + a - b. -/
def overlapTriples (EL ER B : List Nat) (N : Nat) : List (Nat × Nat × Nat × Nat) :=
  EL.flatMap (fun a => ER.flatMap (fun b => B.flatMap (fun x =>
    (B.filter (fun y => decide (x + a + N = y + b))).map (fun y => (a, b, x, y)))))

/-- (e) |P_L ∩ P_R| with labels. -/
def overlapCount (EL ER B : List Nat) (N : Nat) : Nat :=
  (overlapTriples EL ER B N).length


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

/-! ### PROVED: (e) sees ownership that (d) cannot -/

/-- PROVED (by `decide`): the two cases share the same endpoint-triple
    pattern [(5, 1)] (E = [0], B = [5, 6], H = 6), but their ownership
    ledgers differ completely. Case 1 (A = [0,5,6,14], N = 15, E_R = [14]):
    the escaped seam distance 1 is bulk-owned by (5, 6) and the overlap
    ledger has 1 entry. Case 2 (A = [0,5,6,13], N = 15, E_R = [13]): the
    escaped seam distance 2 is unowned and the overlap ledger is empty.
    Both A are Sidon (differences {5,6,14,1,9,8} and {5,6,13,1,8,7}).
    This is the finite witness that (d) — triples at one scale, no
    ownership — cannot see what (e) sees, and why (d) as a standalone
    candidate is KILLED by the Dec 10, 06:51 constraint. -/
example : endpointTriplePatterns [0] [5, 6] 6 = [(5, 1)] ∧
    multiscaleLedger [0, 5, 6, 14] [0] [0] 1 = [(1, 0), (0, 0)] ∧
    multiscaleLedger [0, 5, 6, 13] [0] [1] 1 = [(0, 0), (0, 1)] ∧
    overlapCount [0] [14] [5, 6] 15 = 1 ∧
    overlapCount [0] [13] [5, 6] 15 = 0 := by
  decide

/-- PROVED (by `decide`): the escaped seam set and its owner in case 1:
    Esc = {1} and o_A(1) = (5, 6). -/
example : escSet [0] [0] = [1] ∧ ownerPair [0, 5, 6, 14] 1 = some (5, 6) := by
  decide

/-- PROVED (by `decide`): the exact finite ownership bounds on case 1
    (l = r = 1, n = 2, d = 0, E = 1, K = 1): the shell bound K² ≤ 2E + d²,
    the matching bound |I ∩ C| ≤ 9nK, and the full inequality
    2738E + 1369d² ≥ n² (4225d18 §1, finite instance). -/
example : maxShell [0] [0] 1 ^ 2 ≤ 2 * escCount [0] [0] + 0 ∧
    matchCount [0] [0] ≤ 9 * (2 * maxShell [0] [0] 1) ∧
    2 * 2 ≤ 2738 * escCount [0] [0] + 1369 * 0 := by
  decide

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
    the pinned pattern list, not a count.
    SUPERSEDED as the live forcing claim by `multiscale_rigidity_SPEC`
    below (Dec 10, 06:51): the triple test must be run under ownership and
    across scales, i.e. on the ledger, not on the bare pattern list. -/
theorem triple_forcing_SPEC (E B : List Nat) (H : Nat)
    (HasEnds Covered : Prop) (Forced : Nat × Nat → Prop)
    (hE : HasEnds) (hC : Covered) :
    ∃ p ∈ endpointTriplePatterns E B H, Forced p := by
  sorry

/-! ### SPEC (e): the multiscale ownership ledger -/

/-- SPEC — OPEN (the counting content of 4225d18 §1; the scalar combination
    is NOT open). From the shell bound (K² ≤ 2E + d²), the matching bound
    (|I ∩ C| ≤ 9nK), and the balance identity (n² = 4lr + d²) follows the
    exact inequality 2738E + 1369d² ≥ n² — hence at saturation
    liminf E/√N ≥ 1/1369: multiscale diffusion is NOT an escape from
    macroscopic ownership transport. The scalar step from the three
    hypotheses is ALREADY Lean-proved in OwnershipEscapeScalar.lean
    (24d3042, `escape_bound`, standard axioms) and is cited here, not
    duplicated. The open content is the two counting hypotheses
    (hshell, hmatch), written-not-Lean-certified in the note. -/
theorem ownership_forced_SPEC (L R : List Nat) (J n l r K e d : Nat)
    (hl : l = L.length) (hr : r = R.length) (hn : n = l + r)
    (hd : d = if l ≥ r then l - r else r - l)
    (hK : K = maxShell L R J) (he : e = escCount L R)
    (hbal : n * n = 4 * (l * r) + d * d)
    (hshell : K * K ≤ 2 * e + d * d)
    (hmatch : matchCount L R ≤ 9 * (n * K)) :
    n * n ≤ 2738 * e + 1369 * (d * d) := by
  sorry

/-- SPEC — bookkeeping (true by construction: the dyadic shells
    [2^j, 2^(j+1)) partition the seam distances, so every c ∈ Esc is
    counted exactly once, as owned or unowned). Stated so the ledger's
    total is pinned to |Esc|; the proof is a partition argument, deferred
    to the Mathlib port. -/
theorem ledger_partition_SPEC (A L R : List Nat) (J : Nat)
    (hJ : ∀ c ∈ escSet L R, c < 2 ^ (J + 1)) :
    (multiscaleLedger A L R J).foldl (fun acc p => acc + p.1 + p.2) 0 =
      escCount L R := by
  sorry

/-- SPEC — OPEN (4225d18 §3, written + replayed: 158 carrier witnesses).
    Per-label matching: for fixed endpoint labels (a, b), an overlap entry
    is unique — the owner pair is pinned by the realized seam distance
    N + a - b under Sidon uniqueness. The fixed-a / fixed-b versions (no
    two entries with the same a share a lower owner; likewise b / upper)
    follow the same interchange argument and are the capacity caps the
    rigidity argument would use. Stated, not proved: the proof is
    sum-uniqueness, not yet in Lean. -/
theorem overlap_matching_SPEC (EL ER B : List Nat) (N : Nat)
    (Sidon : Prop) (hS : Sidon)
    (a b x1 y1 x2 y2 : Nat)
    (h1 : (a, b, x1, y1) ∈ overlapTriples EL ER B N)
    (h2 : (a, b, x2, y2) ∈ overlapTriples EL ER B N) :
    x1 = x2 ∧ y1 = y2 := by
  sorry

/-- SPEC — OPEN (the MULTISCALE-RIGIDITY GATE, Sven Dec 10, 06:51). The
    shape of the live gate claim: under ends + near-complete short-distance
    occupation, the multiscale ledger is rigid — its total is forced
    (`ForcedTotal`: ≥ (1/1369)·√N scale, from `ownership_forced_SPEC`),
    no fixed dyadic scale carries a positive fraction (`Delocalized`:
    4225d18 §2, no fixed transition-scale window absorbs a positive
    fraction of the forced escaped ownership), and the per-label matching
    caps (`overlap_matching_SPEC`) hold — and these three together force a
    bad window. `BadWindow` is left abstract: pinning the exact bad-window
    predicate from the ledger IS the multiscale-rigidity argument, owned by
    the Sidon coordinator. The remaining mathematical step is arithmetic
    (4225d18 §4): a forbidden configuration among several overlap labels
    whose integer equalities force a repeated difference — pure capacity
    cannot finish (abstract graphs accommodate all lr edges on disjoint
    bulk vertices, degree ≤ 1, spread over N/M windows). -/
theorem multiscale_rigidity_SPEC (A L R : List Nat) (N J : Nat)
    (HasEnds NearCompleteOccupation ForcedTotal Delocalized BadWindow : Prop)
    (hE : HasEnds) (hO : NearCompleteOccupation)
    (hF : ForcedTotal) (hD : Delocalized) :
    BadWindow := by
  sorry

#print axioms transport_comparison
#print axioms rigidity_assembly
#print axioms window_forced_SPEC
#print axioms fillingCost_lower_SPEC
#print axioms fillingCost_upper_SPEC
#print axioms seamGap_uniform_SPEC
#print axioms triple_counting_SPEC
#print axioms triple_forcing_SPEC
#print axioms ownership_forced_SPEC
#print axioms ledger_partition_SPEC
#print axioms overlap_matching_SPEC
#print axioms multiscale_rigidity_SPEC

end ForcedWindow
