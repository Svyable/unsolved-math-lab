# FC top-25 attacks — Cluster B: BSD / ERH (open Millennium)

Setup date: 2026-12-16. Source pinned: `google-deepmind/formal-conjectures@599cfdfc`
(full SHA `599cfdfc8758de33186b134b3da34563305b7e9c`), verified via gh API raw file fetch.
Targets from Sven's ranked sorry list: #5, #6, #11 (BSD), #19 (ERH).

**Exact label for the whole cluster: OPEN conjectures. This is attack
architecture — decomposition, interfaces, kill criteria — not closure.
No conditional result below is dressed as a solution. No novelty claim
without a prior-art audit.**

Certification bar for anything landed from these specs: Lean exit 0,
`-DwarningAsError=true`, zero sorry/admit/native_decide, transitive axioms
only `propext` / `Classical.choice` / `Quot.sound`, positive + falsifier +
boundary controls, exact-head CI. Approval boundary: auto-merge own-repo
exact-head-green scope-clear no-hold PRs only; Palomar submit, upstream FC
PRs/comments, Postprint/arXiv, external messages = Sven's explicit yes.

---

## 0. Verified exact statements at 599cfdfc

### BSD — `FormalConjectures/Millennium/BSD.lean` (123 lines)

Definitions (namespace `WeierstrassCurve.Affine.NumberField`,
`{K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)`):

```lean
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

noncomputable def bsdQuotient [E.IsElliptic] : ℝ :=
  E.period * Point.regulator E * Nat.card E.tateShafarevich *
    E.toProjective.tamagawaProduct /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

def StrongBSD [E.IsElliptic] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E
```

with (`FormalConjectures/Wikipedia/HasseWeil.lean`):

```lean
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
```

Targets, all `@[category research open, AMS 11 14]`, all `sorry` at pin:

| # | Declaration | Statement |
|---|---|---|
| 5 | `WeierstrassCurve.Affine.NumberField.strongBSD [E.IsElliptic]` | `StrongBSD E`, general number field K |
| 6 | `WeierstrassCurve.Affine.Rat.strongBSD` | `NumberField.StrongBSD E`, E over ℚ |
| 11 | `WeierstrassCurve.Affine.NumberField.weakBSD [E.IsElliptic]` | `WeakBSD E`, general K |

Also present: `Rat.weakBSD` (open, sorry) and the API lemma
`StrongBSD.weakBSD` (proved, no sorry). Note the DD2010 reading: the
continuation is *asserted*, not assumed, so WeakBSD ⇒ Hasse–Weil
continuation existence, which is itself `research open` for general K
(`exists_hasMeromorphicContinuation`, sorry) but `research solved` over ℚ
(`exists_hasAnalyticContinuation_rat`, sorry in FC, classical modularity).
Mordell–Weil finite generation is `research solved` in FC
(`EllipticCurveRank.mordell_weil`, sorry in FC file, formal proof linked),
so `finrank ℤ E.Point` is the genuine rank, not junk — *provided* that
instance is the one in scope (`attribute [local instance]
EllipticCurveRank.mordell_weil` in BSD.lean).

Statement-audit obligations before any attack claims progress:
`E.period`, `Point.regulator`, `E.tateShafarevich`, `tamagawaProduct` are
FC-side definitions (not Mathlib — verified: Mathlib has no `tamagawa`,
EC regulator, or EC Sha; its `tateShafarevich` hit is homological Sha).
Each must be checked non-vacuous / correctly normalized (DD2010
non-normalised regulator, √|discr K| factor) before a coefficient result
means anything. A wrong normalization makes StrongBSD *false as stated*,
which is a falsifier outcome, not a proof obligation.

### ERH — `FormalConjectures/Millennium/RiemannHypothesis.lean` (128 lines)

```lean
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ,
    0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

@[category research open, AMS 11]
theorem extended_riemann_hypothesis (K : Type*) [Field K] [NumberField K] :
    ExtendedRiemannHypothesis K := by sorry
```

Critical context in the same file: `riemannHypothesis` and
`generalized_riemann_hypothesis` (Dirichlet L, primitive χ) are tagged
`@[category research solved, formal_proof using lean4 at
leanprover-community/riemann-hypothesis]` — the Alpöge archive, machine-
verified (Sutherland compile, Lean FRO + Mathlib Initiative certification,
nanoda/con-leche/lean4lean, standard axioms), with standing caveats: no
human end-to-end read, Clay still lists RH unsolved, Dirichlet L-functions
only. ERH is open precisely where Dedekind zeta leaves Dirichlet territory:
general K needs Artin L-functions.

**Vacuity trap (falsifier, formalized in the flip file):**
`ExtendedRiemannHypothesis K` quantifies over continuations `Z`. If no
`IsDedekindZeta K Z` exists, ERH holds vacuously and says nothing about
zeros. Existence of the continuation (classical: Hecke) is a separate
obligation; Mathlib's `NumberField.dedekindZeta` is only the Dirichlet
series (junk 0 outside Re s > 1) plus residue asymptotics
(`tendsto_sub_one_mul_dedekindZeta_nhdsGT`) — no continuation in Mathlib
(verified in local Mathlib cache, toolchain v4.36.0).

---

## 1. Known partial results — exact scope (classical, not Lean, not ours)

### BSD
- **Over ℚ, continuation:** modularity (Wiles; Breuil–Conrad–Diamond–Taylor)
  ⇒ analytic continuation + functional equation. FC tags this solved.
- **Over ℚ, analytic rank ≤ 1:** Gross–Zagier + Kolyvagin ⇒ algebraic rank
  = analytic rank and Sha finite. This is weak BSD + Sha-finiteness for
  analytic rank 0 and 1 only. Analytic rank ≥ 2: open in general.
- **p-parts / leading coefficient:** large partial literature (Iwasawa
  theory, Skinner–Urban, etc.) under hypotheses (ordinary, etc.); the full
  strong formula over ℚ is open. No Lean formalization of any of this is
  known to us; do not claim one without audit.
- **General number field K:** continuation itself is open in general
  (Hasse–Weil / modularity over K is partial: Hilbert modular forms for
  totally real K, etc.). Rank 0/1 results exist under modularity
  hypotheses. Target #5/#11 therefore strictly contain an open
  continuation problem before any rank statement.

### ERH
- **K = ℚ:** ERH(ℚ) is RH (ζ_ℚ = ζ). Follows from the tagged-solved RH
  once the series identity + continuation uniqueness are formalized.
- **K abelian over ℚ:** ζ_K factors as product of Dirichlet L-functions
  (Kronecker–Weber / class field theory) ⇒ ERH(K) follows from GRH for
  Dirichlet L, tagged solved via Alpöge. Quadratic K is the smallest case:
  ζ_K = ζ · L(χ_d).
- **K general:** ζ_K = ζ · ∏ Artin L(ρ) over nontrivial irreps of the
  Galois closure group; ERH ⇔ GRH for Artin L-functions. Open. This is
  the same wall as Sven's explicit-formula lane but one level up:
  Dirichlet explicit formula (3CORE) does not touch Artin factors.
- **Equivalences/consequences:** prime-ideal theorem error terms,
  Chebotarev effective bounds — conditional bridges, explicit premise
  ERH, never axiom.

## 2. Mathlib support / gaps (verified in local cache, v4.36.0)

Present: `NumberField.dedekindZeta` series + residue; Dirichlet
`LFunction`, `riemannZeta`, `RiemannHypothesis` def; EC `LFunction`
arithmetic function + `LSeries` (Euler factors, convergence region);
`meromorphicOrderAt` / `meromorphicTrailingCoeffAt` API; Mordell–Weil
statement infrastructure via FC.
Absent: Dedekind zeta continuation; Artin L-functions; EC L-function
continuation (any field); modularity; Gross–Zagier/Kolyvagin; EC Sha /
regulator / Tamagawa / period as Mathlib notions (FC defines its own —
audit those definitions, §0).

Sven-lane bridge: explicit-formula core (`Svyable/explicit-formula-core`,
3CORE) has exponent-2 smoothed bound for primitive χ ≠ 1 under GRH
proved, Spec.lean 4 sorries, χ=1 statement Lean-proved false as stated —
correction is Sven's pending decision, do not edit Spec.lean. ERH attack
reuses 3CORE only through the Dirichlet-factor route (abelian K); the
Artin wall is new infrastructure, same shape as 820/855 analytic core.

## 3. Flip lemmas — landed now (interface, exact label)

`formalization/lean/fc-top25/ClusterBFlip.lean` (Mathlib import
`Mathlib.Basic.Complex.Basic`, continuity predicate abstracted):

- `ClusterB.ERH.extendedRH_of_no_continuation` — **FALSIFIER/audit:**
  ERH vacuous without continuation existence. Kills any "ERH proved"
  claim that doesn't also exhibit `IsDedekindZeta`.
- `ClusterB.ERH.zerosOnLine_mul`, `extendedRH_of_factorization` —
  **THEOREM (conditional interface):** pointwise strip factorization
  Z = Z₁·Z₂ + factor zero-properties ⇒ ERH conclusion. This is the exact
  bridge quadratic/abelian K must cross; premises explicit, never axioms.
- `ClusterB.BSD.StrongShape.weakShape`, `strongShape_iff` —
  **THEOREM (decomposition interface):** strong = weak witness + Sha
  finite + coefficient, three independent obligations, dispatch separately.

These are interface theorems. They close nothing. Clone inherits plan,
never status.

## 4. Per-target attack spec

### #19 ERH — dispatch order
1. **ERH(ℚ) from RH.** Obligations: (a) `dedekindZeta ℚ = riemannZeta`
   on Re s > 1 (series identity in Mathlib terms); (b) uniqueness:
   `IsDedekindZeta ℚ Z` ⇒ Z = ζ on {1}ᶜ (identity theorem,
   `DifferentiableOn` + agreement on Re s > 1); (c) apply RH premise
   (explicit hypothesis or Alpöge-archive import — Sven decision which;
   archive import is a toolchain/dependency decision, not assumed).
   Win: `ExtendedRiemannHypothesis ℚ` unconditional modulo (c) choice.
   Kill: series identity false as Mathlib defines `dedekindZeta`
   (normalization audit first).
2. **ERH(quadratic K).** Obligations: ζ_K series factorization
   ζ · L(χ_d) on Re s > 1; continuation factorization on strip;
   feed `extendedRH_of_factorization` with RH + Dirichlet GRH premises.
   Win: first non-ℚ ERH family. Kill: χ_d conductor/primitivity mismatch
   making factor L-function the wrong one (imprimitive zeros are extra
   Euler factors — check strip zeros of the imprimitive factor).
3. **Continuation existence, general K** (Hecke): theta/Mellin route.
   This is the anti-vacuity obligation; without it #19 has no content.
   Large; spec separately before dispatch.
4. **Artin wall:** general K. No dispatch until 1–3 land; falsifier =
   any claimed proof not exhibiting Artin L input.

Landing: `Svyable/unsolved-math-lab`, branch `research/fc-top25-cluster-b`
(this PR), module `formalization/lean/fc-top25/`; a dedicated repo only on
Sven's word. Compiled exit 0 `-DwarningAsError=true`, standard axioms only, via an
existing rc2 Mathlib cache (`lake env lean`); Mathlib-gap audit read a
v4.36.0 cache. Do not bump Sven's rc2-pinned lanes.

### #6 Rat.strongBSD — dispatch order
1. **Definition audit** (period/regulator/Sha/Tamagawa normalization vs
   DD2010). Kill criterion: quotient mis-normalized ⇒ statement false as
   stated; report as FALSIFIER with explicit curve computation, do not
   "fix" upstream without Sven yes.
2. **Continuation transport:** FC `exists_hasAnalyticContinuation_rat`
   is tagged solved but sorry in-file; a Lean proof needs modularity —
   not formalizable now. Interface only: conditional bridge with
   continuation as explicit premise.
3. **Rank ≤ 1 conditional bridge:** premise = analytic rank ≤ 1 +
   Gross–Zagier/Kolyvagin as explicit hypotheses (named, never axioms)
   ⇒ weak BSD + Sha finite for that curve. Label conditional.
   Coefficient formula remains open even at rank ≤ 1 in full generality
   in Lean terms (classical p-part results are hypothesis-laden).
4. Win condition for the cluster is *not* #6 closure; it is audited
   decomposition + conditional bridges with exact premises.

### #5 / #11 NumberField BSD
Strictly harder than #6: continuation open for general K. Dispatch only:
definition audit (shared with #6), decomposition interface (landed),
and the reduction `StrongBSD(K) ⇒ HasseWeil continuation(K)` made
explicit as a named obligation so no one mistakes weak BSD for a pure
rank statement. Kill: any attack plan that assumes continuation for
general K without flagging it as the open Hasse–Weil problem.

## 5. Next dispatch (one lemma each)

- ERH: series identity `dedekindZeta ℚ = riemannZeta` on Re s > 1 +
  continuation uniqueness ⇒ ERH(ℚ) modulo RH premise choice (Sven).
- BSD: DD2010 normalization audit of `bsdQuotient` ingredients with one
  explicit curve (e.g. 37a1, rank 1) computed against known values;
  outcome THEOREM (definitions match) or FALSIFIER (mis-normalized).
- Both: no Palomar/upstream/posting/external action without Sven yes.
