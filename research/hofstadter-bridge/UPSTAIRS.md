# Upstairs — candidate coordinates above GRH / ZFC / Collatz

Sven, Dec. 11, 2026, 20:01 CST: "So what are the dimensions above GRH
ZFC and Collatz?" … "Upstairs" … "Go there."

Synthesis only. **No equivalence is claimed anywhere in this file.**
Candidate analogies are labeled candidate; each carries a promotion
test (the exact lemma that would make it a bridge) and a falsifier.
Proof status is never inherited across a projection, a limit, or a
resemblance. Shared premise is accounting; shared explanation
requires the exact bridge lemma.

## 0. The first correction: upstairs is typed, not Euclidean

The candidate upstairs point is not a point in R^4. It is
type-heterogeneous:

```text
(S, C, B, R) = (symmetry action, curvature/strength poset,
                singularity budget, reflection rank)
```

Symmetry is group/action-valued, curvature is at best partially
ordered, singularity budget is cardinal- or dimension-valued,
self-reference is ordinal/rank-valued. Anything smoother than that
is currently vocabulary before geometry. The three downstairs
shadows read the same four coordinates in three different types:

| Coordinate | Spectral shadow (GRH) | Logical shadow (ZFC) | Dynamical shadow (Collatz) |
|---|---|---|---|
| Symmetry S | Involution s↦1−s, fixed locus = critical line; unitary dual, real spectrum | Absoluteness class: truth invariant across transitive models / forcing | 2-adic shift conjugacy Φ:Z₂→{0,1}^ℕ, Haar measure; **no** odd-p factor |
| Curvature C | Zero repulsion/rigidity: GUE pair correlation, log number variance, Katz–Sarnak type | Consistency-strength poset; proof-theoretic ordinal; inner-model calibration | Lyapunov pair: archimedean ½log(3/4)<0 vs 2-adic +log 2 per step |
| Singularity budget B | Analytic conductor log C; pole order; Siegel zero; Deuring–Heilbronn repulsion | (cf κ, 2^{<κ}, pcf, large-cardinal cost) at ℵ_ω/ℵ_{ω+1}; SCH/GCH/◇/□ | Exceptional set E⊂Z₂: μ(E)=0, dim_H E = h(α_c)/log 2 ≈ 0.950, rate I(α_c)≈0.035 |
| Self-reference R | **None intrinsic** — self-pairing/trace formula only (killed as stated) | Gödel encoding, Lévy–Montague reflection, inaccessible V_κ⊨ZFC | Paid-path minimax = min-cut duality, exact finite, open in limit |

## 1. The wrapping, made exact (Sven's image, audited)

"An infinite line wrapped around a finite space is Mandelbrot is a
circle but … a square is also 4 singularities where the circle is
infinite."

- **Wrapping is a theorem, 2-adically.** Z₂ = lim← Z/2^k is the
  compact space wrapping the infinite line Z (dense in Z₂), as
  R→R/Z wraps R. Accelerated Collatz T extends continuously to Z₂;
  parity-itinerary Φ conjugates T to the one-sided shift; Haar
  measure invariant/ergodic/mixing, parity bits i.i.d. fair a.e.
  (Terras/Lagarias). Caveat: T does **not** descend to the solenoid
  (R×Z₂)/Z, since T(x+n)≠T(x)+n. The solenoid models the wrapping,
  not the dynamics.
- **The asymmetry is load-bearing.** No continuous extension to Z₃
  or profinite Ẑ: for odd p, even and odd integers are both dense
  in Z_p, parity is not p-adically continuous. The 3-adic side is
  digit deletion (odd step lands at 2 mod 3, erases a ternary
  digit; every step erases one binary digit). Any upstairs space
  must be intrinsically asymmetric (2-adic × archimedean), unlike
  an Euler product over all primes. Symmetric-profinite analogy:
  **killed**.
- **Circle vs square = curvature concentration, exact.** Gauss–
  Bonnet: total turning 2π either way; circle spreads κ ds evenly,
  square concentrates π/2 Dirac masses at four corners. Collatz
  analogue: entropy/large-deviation budget, log 2 per step (one
  bit erased), even under Haar, concentrated on exceptional
  itineraries at rate I(α)=D(α‖½); corners are α=0 (x=0) and α=1
  (x=−1), fixed points of T on Z₂.
- **Mandelbrot, honestly.** External angles double θ↦2θ — same
  symbolic 2-shift. But ∂M has Hausdorff dimension 2 (Shishikura):
  singularity maximally *distributed*, not four corners; and
  z²+c is branched at 0 while T:Z₂→Z₂ is an unramified 2-to-1
  covering with no critical point. Exact overlap is symbolic
  dynamics only (Cantor Julia set conjugate to full 2-shift).
  Square image for M: **falsified as stated**; survives as
  curvature-concentration metaphor with named falsifier.

## 2. Spectral shadow (GRH)

Proved classical downstairs: functional equation involution,
conductor budget, Deuring–Heilbronn, zero-free regions, Katz–Sarnak
(function fields; partial number fields), explicit formula.
Portfolio already owns one real conditional bridge: smoothed
explicit formula, exponent-2 bound for χ≠1, Lean-checked under GRH
as explicit hypothesis (820/855 lane) — conditional, not
unconditional. GUE for single ζ and Hilbert–Pólya operator: open.
Self-reference coordinate on this shadow: **killed** — Rankin–
Selberg self-pairing and trace-formula duality are fully explained
without diagonalization; calling them self-reference is vocabulary
before geometry.

Promotion tests (sharpest first):

1. **Character-sum transfer.** Compute exact coefficients c_χ in
   S_k(x) = main + Σ_χ c_χ ψ(x,χ) + O(·) for prime Collatz
   survivors with fixed parity vector, small k, exact rationals.
   Some c_χ≠0 ⇒ GRH theorem-controls survivor-density error via
   proved explicit formula (two-way traffic). All c_χ=0
   structurally ⇒ kill cleanly. Decisive either way, computable now.
2. **Budget repulsion (Deuring–Heilbronn for charts).** Define
   budget B_k before witnesses; prove Σ exceptional costs ≤ B_k
   and one witness consuming ≥B_k−δ forces all other charts inside
   allowance. Falsifier: two independent full-strength witnesses
   in one budget.
3. **Spectral gap = min-cut.** −log gap(T_k) vs paid-path min-cut
   agree up to k-independent constants, gap governed by zero-free
   region. Falsifier: gap and cut decouple as k→∞ either direction.

## 3. Logical shadow (ZFC)

Known theorems: arithmetic absoluteness (RH Π⁰₁-expressible,
Collatz ∀n∃k T^k(n)=1 is Π⁰₂; both absolute across transitive
models with same ω; forcing cannot move their truth), Shoenfield
Σ¹₂ absoluteness, Goodstein/Kirby–Paris calibration (true Π⁰₂,
unprovable in PA, ε₀-strength), Lévy–Montague reflection, Gödel II.
Colouring statements at ℵ_{ω+1} are the opposite type: forcing,
◇, □, GCH data genuinely matter (1168/1218/1173 lane).

Promotion tests:

1. **Absoluteness audit.** Pin exact arithmetic encodings RH Π⁰₁,
   Collatz Π⁰₂, GRH encoding audited; prove absoluteness for those
   exact statements. Kill: encoding secretly quantifies over
   reals/zeros non-arithmetically.
2. **Consistency-strength calibration.** Exact equivalence over
   weak base between a natural termination statement and
   1-Con(PA)/ε₀-induction/fast-growing totality. For Collatz: PA
   proof places it low; independence via nonstandard survivor
   places it above PA. Kill: PA proof, or no exact equivalence —
   mere hardness is not curvature. Scalar curvature is false in
   general (poset, not line).
3. **Singular-cardinal separation 1168/1218.** Exact principle P
   (□_{ℵ_ω}, ◇_{ℵ_{ω+1}}(S), SCH/GCH pattern) with ZFC⊢P→colouring
   conclusion and forcing/inner model ¬P + opposite conclusion,
   cardinals/GCH preserved. Kill: ZFC decides it outright, budget
   zero for that target.

## 4. Dynamical shadow (Collatz)

Theorems: 2-adic shift conjugacy, Haar ergodicity, Lyapunov pair
(drift reverses at odd-frequency α_c=log2/log3≈0.631), exceptional
set dimension ≈0.950 measure zero, Terras density-1 stopping,
Krasikov–Lagarias x^{0.84}, Tao log-density almost-bounded — all
∀-almost, none ∀. Lemma D (density zero, no AP) fits a
large-deviation set, not a subshift of finite type. The 222
survivors / 54 classes mod 1536 are a finite certificate, a point
sample; the coordinate exists only as scaling limit k→∞, and
status is not inherited across that limit.

Promotion tests:

1. **Pressure zeros vs GRH analogy.** Weighted transfer operator
   L_s has exact spectrum {λ(s),0}; resonances λ(s)=1 ⇔
   1+3^s=2^{s+1}, roots at s=0 **and** s=1 — two real parts kill
   any single-critical-line claim unless one root is principledly
   trivial. No self-adjointness, no functional equation: analogy
   must supply both or die. Exact falsifier already in hand.
2. **Survivor scaling exponent.** N_k survivors at successive
   moduli under fixed Profile-214 rule; prediction
   log N_k/(k log 2) ≲ 0.950 with per-level cut cost bounded
   below. Exponent →1 falsifies singularity-budget reading;
   exponent <0.950 + uniform gap = first mechanism-level evidence.
3. **Quantifier-gap lemma.** Every upstairs coordinate here
   (measure, dimension, drift, entropy) is ZFC-provable and cannot
   distinguish nonempty E⊂Z₂ (contains −1, 0, periodic points)
   from a hypothetical integer survivor. Promotion requires the
   explicit uniformity lemma swapping ∀-a.e. for ∀n∈ℕ — Sven's
   ∃ε∀family vs ∀family∃ε_family distinction. A bridge not
   naming this lemma is an analogy, not a route.

## 5. The million-line Lean point

"It shrinks back to a million line lean point." Exact version:
infinite proof/search space collapses to a finite proof term;
kernel check finite; exit 0 + standard axioms (propext,
Classical.choice, Quot.sound) certifies derivability from those
axioms. Gödel II bounds the point: it certifies the derivation,
not consistency/truth of the axiom system from inside itself.
Promotion test: formalized soundness bridge — kernel acceptance
with standard-axiom closure ⇒ φ in every model of those axioms;
any self-certification claim names its added reflection principle.
Falsifier: hidden custom axiom / trust-base gap in closure.
Status: known theorem; "finite wrapping of infinite proof space"
is candidate analogy, not equivalence. The point is where all
three shadows must eventually land to count as proved — spectral
conditional, logical absoluteness, dynamical certificate all earn
status only there, separately, per closure.

## 6. What would make upstairs real

One object, one structural theorem, two genuinely different
results recovered — same test as Alpöge's higher definition
(ledger B11, lead not PURE). Until then upstairs is a typed
coordinate system for ranking obligations: symmetry type tells
you what cannot move (absoluteness, involution, shift), curvature
tells you the price of moving (strength poset, repulsion, drift),
budget tells you where the corners are (conductor, ℵ_ω, E), and
reflection rank tells you what the system can certify about
itself (Gödel, kernel point, cut duality). Nine promotion tests
above; three are computable/auditable now (character-sum c_χ,
pressure roots already exact, absoluteness encodings). Run those
before believing any of it.

Ledger rows B16–B21 record these as candidate-analogy / killed
with promotion tests. The mirror reflects; Lean decides.
