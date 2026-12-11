# Family 3 — Cross-problem bridges

Doctrine applied throughout: pyramid → bridge → clone; **the clone
inherits the proof plan, never the proof status**. Every bridge below
states source + certification, target obligation, the exact bridge
lemma with quantifiers, what crossed vs what is still to prove,
explanation vs shared premise, mechanism vs crossing rows, kill
condition, cheap test, leverage 1–10. **Proposed ≠ result.** The cross
slice was killed hardest in bridges-1000, so name collisions are
killed on sight: a shared word ("compactness", "budget", "short",
"cover", "determinant") is not a bridge. A bridge exists only when a
lemma stated in the target's own objects would discharge a named
target obligation, and its hypotheses are not the target obligation
restated.

Verdict classes: **proved** = the bridge lemma itself is proved
(abstractly or in both instantiations; this does *not* solve either
target); **proposed** = exact lemma stated, open, with a kill
condition; **killed** = correspondence false, direction reversed, or
restatement — do not reopen without new objects.

## Ledger (12 bridges: 2 proved, 5 proposed, 5 killed)

| ID | Bridge | Verdict | Leverage |
|---|---|---|---|
| X1 (a) | Collatz τ profinite compactness ↔ Sidon 𝒫 compactness | killed (mechanism); skeleton proved both sides | 2 |
| X2 (b) | Lemma B witness cylinder ↔ Sidon endpoint cluster / Σα²≤1 | killed | 1 |
| X3 (c) | GRH determinant budget ↔ Sidon D Gram encoding | proposed (Sidon-native encoding only); GRH clone killed | 6 |
| X4 (d) | C5 spread/selection ↔ atlas exact union 75.42% | killed for cover-all | 3 |
| X5 (e) | Landau criterion ↔ explicit-formula core | proposed (architecture / χ=1 normalization); killed for truncation/Bach | 4 |
| X6 (f₁) | Hardy finite subcover → Collatz atlas assembly, quantitative | proposed | 5 |
| X7 (f₂) | Hardy finite subcover → Sidon ε | killed | 1 |
| X8 (g) | Structured-subclass exclusion: S-ray AP ↔ cyclic/Singer Sidon | proved (template, both instances written) | 6 |
| X9 (j) | Inf-margin finite-refinement lemma: Hardy / Lemma B / atlas / Sidon | proved (abstract); instantiations open | 7 |
| X10 (k) | GRH centering identity ↔ Sidon three-defect identity | proposed | 3 |
| X11 (n) | Joint-vs-one-sided spurious optimum: Sidon JCO ↔ Collatz two arms | proposed | 4 |
| X12 (i) | E3/E4 summable budget ↔ O-8 gate budget | killed | 1 |

Top leverage: **X9** (one exact quantity — inf margin — prices Hardy,
Lemma B, atlas, and Sidon ε in the same units), then **X3** (only
cross bridge with a concrete, cheaply testable Sidon-native encoding)
and **X8** (only template already proved on both sides). Everything
else is architecture we already have or a name collision.

---

## X1 (a) Collatz τ profinite compactness ↔ Sidon 𝒫 compactness — KILLED as mechanism

**Source + certification.** Collatz: compactness equivalence in
`~/workspace/collatz/paid-gate-adapter/attack/front1-atlas/ATLAS-COVERALL.md`
§4 — written proof + exact computation (verifier exit 0), **not
Lean-checked**. Locus `X_C = {τ ∈ ℤ₂×ℤ₃ : τ₃ ≡ 1 (mod 3)}`, template
validity classes clopen (residue classes mod `2^p3^q`), gates
eventually `c < w`. Extended atlas exact union density `0.754162`
(568 classes, modulus `2¹²·3⁹`); smallest fully-uncovered cube
`t ≡ 1054 (mod 2592)`. ML-SHRINK at `τ = (−1,1)` open
(`front2-lowcost/LOWCOST.md` §6; exact computation, excursion cap
`α ≤ 4096`, frontier exhausted — bounded evidence, not proof).
Sidon: profile class 𝒫 (P0 bounded `c_N`; P1 vague convergence of
both endpoint measures to `ν = (1/2)dU` at scale `√2 N^{3/4}`; P2
middle uniformity) in
`~/workspace/inverse-path/leapfrog2/front1-classification/CLASSIFICATION.md`
— written proof (V-LSC, λ(σ)≡0, Pareto identity) + scalar Lean
(`ParetoScalar.lean`, exit 0, standard axioms); ML/OWN and B′ open,
nonemptiness of 𝒫 open. Topology dilemma in
`~/workspace/inverse-path/d-term/finite-compactness/FINITE-COMPACTNESS.md`:
defect `d_N` is not lower semicontinuous in any topology weak enough
for compactness of saturating sequences.

**Target obligations.** Collatz: template existence at every τ
(then finite atlas), or one τ with no nearby template ((ii)
obstruction); usability additionally gated on O-8. Sidon: ML/OWN
`∃δ>0 ∀(A_N)∈𝒫, liminf d_N ≥ δ`, plus B′ (every floor-approaching
sequence lies in 𝒫 after subsequence).

**Exact quantifier comparison — this is where the bridge dies.**

- Collatz: `(∀τ∈X_C ∃ template T ∃ clopen nbhd U∋τ, T valid on U,
  gates c<w) ⟺ (∃ finite atlas ∀ large t≡1 mod 3, t covered)`.
  Local property is **open** (a finite syntactic object, decidable
  validity class, explicit radius `2^{-p}3^{-q}`); compactness of a
  fixed space converts ∀-point to finite subcover. Obstruction is a
  **point**: `∃τ ∀ templates, invalid near τ`. `X_C` is nonempty and
  the candidate `τ=(−1,1)` is explicit.
- Sidon: `∃δ>0 ∀ families (A_N)∈𝒫, liminf_N d_N ≥ δ`. There is no
  fixed compact space of points, no neighbourhood of a family, no
  finite certificate at a family. The "local" statement is asymptotic
  along a sequence; the obstruction is a **sequence** with
  `d_N→0`, not a point. Uniformity over families follows from
  per-family positivity only by diagonal splicing (all 𝒫 families
  share the same profile limit ν, so splicing preserves P1/P2) —
  a diagonal argument over sequence space, not a finite subcover.
  𝒫 may be empty, making ML/OWN vacuous and shifting all content to
  B′; `X_C` has no such vacuity escape. The defect `d_N` does not
  descend to the Level-W limit (same weak limit, `d_N→0` or
  `d_N≥δ`), so there is no margin function on a compactification for
  compactness to minimize over.

**Crossed vs to-prove.** Crossed: only the abstract skeleton
"∀-point positivity + compactness/diagonal ⇒ uniformity", which both
sides already own independently. To-prove on each side is the entire
content (template at τ=(−1,1) / ML-SHRINK; ML/OWN + B′), and neither
side's proof technique touches the other's: clopen neighbourhoods and
gate slopes have no Sidon analogue; vague convergence, Fatou, and
renewal profiles have no Collatz analogue.

**Explanation vs premise / mechanism vs rows.** Shared premise
(accounting): both are uniformity statements. No shared explanation:
the Collatz uniformity is over a profinite space with open local
certificates; the Sidon uniformity is over sequences with a
non-LSC asymptotic defect. Zero rows cross.

**Kill condition.** Already triggered: any claimed correspondence
must exhibit a topology on 𝒫-families (or a compactification) in
which (i) saturating sequences have convergent subsequences, (ii)
`liminf d_N` is LSC, (iii) local certificates are open conditions.
Finite-compactness §3 shows (i)+(ii) fail jointly for the natural
candidates. Reopen only with such a topology in hand.

**Cheap test.** Done: the quantifier audit above. Any future
"compactness" proposal must first name the space, the topology, and
the margin function; absence of any one is the kill.

**Leverage 2.** Useful only as a discipline: it forces the Sidon side
to say "diagonal uniformity over sequences", not "finite subcover",
and the Collatz side to say "open local certificate", not "profile".

## X2 (b) Lemma B witness cylinder ↔ Sidon endpoint cluster / bulk budget — KILLED

**Source + certification.** Lemma B:
`lemmaB_witness_blocks_finite_refinement`, Lean-certified standalone
(core-only, exit 0, standard axioms, zero sorry;
`~/workspace/collatz/lemma-b-lean/`), draft PR Svyable/collatz #73,
no merge. Witness: 2-adic ξ in subclass S, nested cylinders
`base c mod 2^c`, prefix forcing, **negative gap
`2^c − 3^{oddCount c} < 0` for every `c ≥ 1`**; conclusion: no finite
refinement cover by positive-gap affine leaves at any depth,
quantified over all finite leaf lists. Witness supply per parent is
computational, not formalized. Sidon: bulk cluster budget — disjoint
thin clusters (diameter `o(N^{3/4})`) of sizes `α_i N^{1/4}` satisfy
`Σα_i² ≤ 1` (written input; boxcar convolution + Cauchy–Schwarz);
endpoint clusters `α = 1/√2` each saturate it (`1/2+1/2=1`), so a
third comparable cluster is impossible. Endpoint realizability
(written, verified): both endpoint profiles **can** coexist in an
actual Sidon set (low-digit placement, nudges `O(N^{5/8})=o(M)`).

**Target obligations.** Collatz: per-parent witness supply (one
valid `LemmaBWitness` per mathematical subclass). Sidon: ML/OWN —
the middle must fill without reusing endpoint-spent differences.

**Purported bridge lemma and why no exact form exists.** A bridge
would need maps `depth c ↦ cluster scale`, `oddCount c ↦ α`,
`sign(2^c−3^{o_c}) ↦ sign(Σα_i²−1)` such that negative gap at every
depth corresponds to budget saturation. None exists:
(i) **Direction reversed.** Lemma B witness is an *obstruction*
object: its existence blocks every finite refinement. Sidon endpoint
clusters are *realizable*: they coexist in genuine Sidon sets, and
saturation excludes only a third cluster, not the clusters
themselves. Cloning Lemma B's conclusion would assert endpoint
profiles cannot occur — refuted by endpoint realizability.
(ii) **Scales incompatible.** Cylinder density `2^{-c} → 0`; cluster
mass `αN^{1/4} → ∞`, with `α²` a normalized pair-difference count
(`Θ(√N)` differences / `√N`). Gap sign is an exponent-ratio condition
`o_c/c > log 2/log 3` along one nested chain; `Σα_i²≤1` is an L²
packing inequality over finitely many clusters at each N, no nesting,
no prefix forcing, no chain.
(iii) **Quantifiers differ.** Lemma B: `∃ξ ∀c≥1, gap_c(ξ)<0 ⟹
∀ finite leaf lists, not a cover`. Bulk budget: `∀N ∀ Sidon A_N
∀ disjoint thin clusters, Σα_i²≤1+o(1)`. The first is a single
limit point defeating all finite objects; the second is a uniform
inequality over finite objects with no limit point.

**Crossed vs to-prove.** Crossed: the accounting slogan "saturation
excludes one more object" (third cluster; positive-gap leaf). That
is premise, not explanation: L² budget vs exponent-ratio sign are
different mechanisms. Nothing to-prove is shared; witness supply and
ML/OWN are untouched by each other.

**Kill condition.** Triggered by endpoint realizability: the Sidon
side of the purported obstruction is constructible. Reopen only if a
Sidon object is found that, like ξ, defeats *every* finite
refinement of some precisely defined cover class — that object would
be a corner family in 𝒫, i.e. a falsifier of ML/OWN, not a bridge.

**Cheap test.** Done (realizability). **Leverage 1.**

## X3 (c) GRH determinant budget ↔ Sidon D Gram encoding — PROPOSED (Sidon-native only), priced exactly

**Source + certification.** GRH scan
(`~/workspace/grh-prose-scan/GRH-PROSE-SCAN.md`, candidate 3): A6/E5
completed Gram determinant nonzero, product-formula size bound after
finite-place index corrections, auxiliary completion paying for the
missing fraction, height budget `α + Σ h_ℓ log ℓ ≤ C`. Certification:
**prose, conditional, uncertified**; targeted reading only (roadmap,
headings, A6 statements via grep; B/C/D/E bodies not read). The theta-lift
Gram determinant is not a difference-set determinant; no encoding of
Sidon data exists in the prose. Sidon target: ML/OWN as in X1;
`d_N = N^{1/4}D_N`, corner `(d,v)=(0,budget)`,
`budget = 1−2√2/3`, `η_N = d_N + (v_N−budget) + o(1)`.

**Exact bridge lemma (the price).** A determinant encoding that
discharges ML/OWN must supply, for every `A∈𝒫` and all large N,
vectors constructed **from A alone** (difference/ownership data, not
from `d_N`) with Gram matrix `G_N(A)`, dimension `m_N`, such that:

1. **Integrality/nondegeneracy:** `det G_N(A) ∈ ℤ`, `det G_N(A) ≠ 0`,
   hence `log|det G_N(A)| ≥ 0` after the chosen normalization.
2. **Profile upper bound:** `log|det G_N(A)| ≤ √N·(η_N − δ₀) + o(√N)`
   for some fixed `δ₀>0`, proved from (P0)–(P2) + Sidon alone.
3. **Naturality:** entries of `G_N(A)` are explicit functions of A's
   pair correlations; neither bound may invoke ML/OWN, `d_N≥δ`, or
   corner exclusion.

Then `η_N→0` forces `det→0`, contradicting (1); hence
`liminf η_N ≥ δ₀`, and by the Pareto identity ML/OWN follows with
`δ=δ₀` (modulo B′ for the ε corollary). **Scale pricing:** the
deficit must be `Ω(√N)` in `log det`. If `m_N ≍ √N` (short-lag
vectors), that is `O(1)` average log-eigenvalue deficit per dimension
— plausible scale. If `m_N ≍ H = N^{3/4}`, need `Ω(N^{-1/4})` per
dimension. If `m_N ≍ N`, need only `Ω(N^{-1/2})` per dimension but
the normalization in (1) must then survive division by the trivial
scale (see autocorrelation test below, where the integrality gap
after normalization is `~N log N`, swamping `√N`).

**Restatement check — what extra is needed.** Without (3), the
encoding is **exactly ML/OWN restated**: given ML/OWN with constant
δ, the fake 1×1 Gram `G = [2^{⌊√N(d_N−δ/2)⌋}]` satisfies (1) and
(2); conversely (1)+(2) prove ML/OWN. So abstract existence of a
determinant budget ⟺ ML/OWN, zero gain. The entire content is (3)
plus nondegeneracy: a natural family whose determinant is *forced*
small near the corner by profile geometry and *forced* integral by
arithmetic. The GRH prose supplies neither the family nor either
bound for Sidon data; its size-vs-divisibility mechanism (p-adic
divisibility at inert primes vs archimedean size) has no Sidon
counterpart — Sidon differences have no inert primes. **The GRH
clone is killed; only a Sidon-native encoding is proposed.**

**Concrete candidate + cheap test.** Cyclic autocorrelation:
`R_A` = Gram of translates of `1_A` in `ℓ²(ℤ_M)`, entries
`r(d)=#{(x,x+d)∈A²} ∈ {0,1}` for `d≠0` (Sidon), `r(0)=k`;
eigenvalues `|Â(ξ)|²`, `det R_A ∈ ℤ`. Missing short differences are
zeros of `r` on `(0,H)` — D is literally the weighted zero pattern
of the Gram's first row. Test numerically on Singer/Bose–Chowla/
Ruzsa sets (known `d≈0.17–0.26`): compute
`M^{-1}log det(R_A/k)` and its scaling in N. Kill criteria:
(a) `det R_A = 0` for some Sidon A (nondegeneracy fails — some
`|Â(ξ)|=0`); (b) normalized log-det deficit is `o(N^{-1/2})` per
dimension or uncorrelated with `d_N` across families (scale fails:
integrality gap `k^{-M}` is `exp(−Θ(N log N))`, so the encoding must
beat its own normalization by `Ω(√N)` in log-det, a relative
precision of `N^{-1/2}`); (c) upper bound (2) provable only via
`d_N` itself (naturality fails). Any one kills this candidate;
survival of all three at several N promotes it to a real target.

**Explanation vs premise / mechanism vs rows.** GRH side: shared
premise only (budget accounting). Sidon-native side: if the
autocorrelation determinant works, the mechanism is genuinely new
(spectral product vs missing-difference pattern) and crosses every
row of 𝒫 at once — that is why leverage is 6 despite the GRH source
contributing nothing but the accounting shape.

**Crossed:** budget shape, scale price `Ω(√N)`, restatement
equivalence. **To-prove:** everything in (1)–(3) for a natural family.

## X4 (d) C5 spread/selection ↔ atlas exact union 75.42% — KILLED for cover-all

**Source + certification.** GRH scan candidate 2: C5 §f02
spread/selection — near-isometry + HS second-moment bound
`T·Σ_s‖B*ρ(s)B‖²_HS ≤ |Γ|(1+ε)(dim S)²` ⟹ spread `3ε/2` ⟹ greedy
translates gain dimension geometrically; few translates near-span:
`dim Σ_{i∈I} im B_i ≥ (1−16ε)D`, `|I|·dim V ≤ (5/2)(1+log((16ε)⁻¹))D`.
Finite-dimensional part proved independently of arithmetic data
(prose; not Lean-checked by us; abstract lemma Lean-able). Atlas:
exact union density `0.754162`, uncovered `0.245838`, survivor cube
`t≡1054 (mod 2592)` (X1 certification).

**Exact encoding existence — the three conditions, priced.** An
encoding discharging cover-all must supply:
1. **Measure-faithfulness:** subspaces `V_i` with
   `dim Σ_{i∈I} V_i ≥ (1−16ε)D ⟹ μ(∪_{i∈I} C_i) ≥ 1−o(1)`, where
   `C_i` are chart classes in `X_C`, μ profinite measure. (The
   indicator encoding `V_i = span{1_{C_i}} ⊂ L²(ℤ/L)` *does* satisfy
   a form of this: uncovered residues support functions orthogonal to
   every indicator, so near-span at `(1−16ε)L` forces uncovered
   density `≤16ε`. Encoding existence is not the blocker.)
2. **Group-orbit form:** C5 hypotheses require the family to be
   translates `ρ(γ)B` of one operator under a group Γ. Atlas charts
   are **not** translates of one template class: 568 classes of
   varying moduli and shapes, and template validity is not
   translation-invariant in `X_C` (dynamics and gate slopes `α,β`
   depend on the actual `t`, not only its class). No Γ, no B.
3. **Exactness:** cover-all is density exactly 1 with empty survivor
   set. C5 concludes `(1−16ε)D` span for `ε>0` — at best uncovered
   density `≤16ε`, never 0. Beating the current atlas needs
   `ε < 0.245838/16 ≈ 0.0154`; proving cover-all needs `ε=0`, whose
   hypothesis is exact orthogonality of translates — i.e. already a
   partition of `X_C`, the conclusion assumed. Dimension gain ≠
   density cover, and near-span ≠ cover, exactly as the scan warned:
   "spanning translates ≠ chart cover-all" is a kill, not a slogan.

**Crossed vs to-prove.** Crossed: abstract Lean-able finite-dim
lemma (worth formalizing on its own merits, no current obligation).
To-prove for any atlas use: (2) in full — a group action making
chart classes an orbit with HS bound at `ε<0.0154`. That construction
would itself be most of cover-all.

**Cheap test / kill.** Attempt the subspace encoding for chart
classes mod 12288 (scan's test): check whether classes form few
translation orbits and compute HS overlaps. Expected kill:
dimension-vs-density mismatch and non-orbit structure. Even if the
test surprises, conclusion caps at density improvement, never
cover-all — cap the claim accordingly.

**Explanation vs premise.** Shared premise: "few pieces cover most of
the space". Mechanisms disjoint: spectral spread of translates vs
exact set union of congruence classes; a survivor refutes an atlas,
a dimension bound refutes nothing. **Leverage 3** (abstract lemma
only).

## X5 (e) Landau criterion ↔ explicit-formula core — PROPOSED architecture; KILLED for truncation/Bach

**Source + certification.** GRH scan candidate 1: A1 signed Landau
criterion + exact centering. Smoothed remainder `R_{d,q}(y)` with
exact centering constant `c_{d,q}`; identity
`R(y) = ∫₁^y E_q(t)/t² dt − c`; one-sided bound `R ≤ y^{β−1}`
eventually for every prime `d` in class ⟹ no L-zeros with
`Re > β`, via residue sign + Landau abscissa lemma
(Montgomery–Vaughan Lemma 15.1) or windowed pole exclusion.
Provenance classical; prose targeted-read (A1 pp.26–44), not
certified, but the lemma itself needs no Alpöge dependency.
Target: explicit-formula core — exponent-2 smoothed bound for
`χ≠1` proved and merged (PRs #1/#3, exit 0, standard axioms);
`Spec.lean` retains exactly 4 sorries: `explicitFormula_truncated`,
`smoothed_explicit_bound` (χ=1 case; χ=1 statement as pinned is
Lean-proved false, correction is Sven's decision),
`bach_lemma1_part3/4`. 820's analytic core and 855 sit downstream of
the same obligations.

**Direction audit — the pin.** Landau runs
`(prime remainder bound) ⟹ (zero-free region)`. The core's open
obligations run the **reverse**: `(GRH / zero location) ⟹ (explicit
formula, prime-sum bounds with explicit constants)`. Therefore:
- **Truncation:** Landau abscissa is qualitative (abscissa of
  convergence of a Mellin transform). It yields no `T`-truncation
  error, no zero-counting `N(T,χ)`, no rate. It cannot discharge
  `explicitFormula_truncated` in any normalization.
- **Bach constants:** no explicit constants anywhere in the
  criterion; `bach_lemma1_part3/4` need numeric bounds. Architecture
  only — and not even the same architecture (sign/abscissa vs
  contour shift + zero sum).
- **χ=1 / centering:** the one genuine adjacency. The centering
  constant `c_{d,q}` is exactly where the principal-character pole
  at `s=1` enters; the core's χ=1 smoothed bound is blocked on a
  false-as-stated Spec whose correction must pin the main term.
  Exact bridge lemma, proposed: *formalize the centering identity
  in core normalizations* — `∀ χ=1 case, ψ_smooth main term =
  (explicit pole contribution) + R(y)` with `R` matching the A1
  identity under the core's `ψ_smooth` definition — *and show the
  corrected χ=1 statement is the one this identity supports.*
  This informs Sven's correction decision; it does not prove the
  corrected bound, which still needs the ζ-side estimates (partly
  closed: (Rζ)+(Gζ) proved) plus the pole-term bookkeeping.

**Crossed vs to-prove.** Crossed: Mellin/residue machinery is
genuinely shared (adjacency, not name collision — same transforms,
same pole). To-prove: Landau abscissa / windowed pole exclusion in
Lean (check Mathlib first for abscissa API; absence = formalize
classical lemma, medium, self-contained), centering identity
statement-match against `ψ_smooth`, and — separately, uncrossed —
all of truncation and Bach.

**Kill condition.** Any claim that Landau discharges a named Spec
sorry other than informing the χ=1 correction is killed by the
direction audit. Reopen only with an implication
`Landau + centering ⟹ explicitFormula_truncated ∨ bach_*` written
with quantifiers; none is plausible.

**Cheap test.** Statement-match audit (one sitting): write Landau's
conclusion and each of the 4 Spec sorries side by side, mark
hypothesis/conclusion direction and where constants live; grep
Mathlib for Landau/abscissa. **Leverage 4** — a reusable classical
Lean lemma and a χ=1 normalization check; zero for Bach/truncation,
and zero as a GRH-import shortcut (publication gate: prose
conditional/uncertified, conclusion import blocked).

## X6 (f₁) Hardy finite subcover → Collatz atlas assembly (quantitative) — PROPOSED

**Source + certification.** Hardy matrix upper inequality
(`~/workspace/unsolved-math-lab/research/hardy-matrix-upper/`):
dimension-3 proved by exact continuous certification (repeated-value
slice + full certificate; exact BigInt replay scripts; **not Lean**,
no general upper-bound claim; rank ≤2 excluded in all dimensions,
counterexample needs rank ≥4 both sides). Method shape: compact
parameter box (normalized singular values), local certificates with
explicit margin on each box, finite subdivision/subcover —
**quantitative only**: the certificate is the finite list plus
margins, no uniformity beyond the box. Atlas target as in X1/X4.

**Exact bridge lemma (quantitative form).** Hardy clone for the atlas
= explicit Lebesgue number. Define radius function
`r(τ) = sup{2^{-p}3^{-q} : ∃ template valid on the (p,q)-cube at τ,
gates c<w}` (0 if none). Cover-all ⟺ `r(τ)>0 ∀τ` (X1 equivalence,
written). Hardy-style assembly needs the quantitative strengthening:
`∃ r₀>0 ∀τ∈X_C, r(τ) ≥ r₀`, from which atlas size and max modulus
are bounded explicitly (`≤` number of `(p,q)`-cubes at scale `r₀`).
Compactness alone gives a finite subcover with **no** bound on size
or modulus; `r(τ)` can a priori →0 approaching a bad τ, and
ML-SHRINK is precisely the question whether `r` (orbit-only shrink
version: `α*(τ)`) degenerates at `τ=(−1,1)`. Low-cost theorems bound
the other direction: shrink slope `α≤ε` forces lookahead modulus
`M ≥ 1/ε` and template count `≥ (1−δ)/(3ε)` (written,
`LOWCOST.md` Thms 2–3) — so a Hardy margin, if it exists, is
expensive exactly where shrink is demanded.

**Crossed vs to-prove.** Crossed: the assembly *form* (local
certificate + margin + finite subdivision = global certificate with
explicit size), and the warning that it is quantitative only.
To-prove: `inf_τ r(τ) > 0` with explicit `r₀` — strictly stronger
than cover-all, and false if ML-SHRINK's obstruction direction holds
for the shrink radius. Clone inherits plan, not status: Hardy's
margin is positive by explicit computation on a finite-dim box;
the atlas margin is an open profinite quantity.

**Kill condition.** ML-SHRINK proved (`α*((−1,1))=1`) kills the
shrink-radius version outright; a sequence `τ_k` with
`r(τ_k)→0` (templates exist but moduli blow up) kills the explicit
`r₀` while leaving cover-all alive — distinguish the two deaths.
**Cheap test:** track max modulus and survivor-cube scale as the
atlas grows (current: modulus `2¹²·3⁹`, survivor cube mod 2592);
if required modulus grows without bound near `(−1,1)` under targeted
search, `r₀` is dying. **Leverage 5:** it converts "finite atlas"
from an existence claim into a priced object (size, modulus,
margin), which is what any eventual certificate must report.

## X7 (f₂) Hardy finite subcover → Sidon ε — KILLED

**Source/target** as X6 / X1. Hardy needs: finite-dimensional compact
parameter space, margin function continuous (Lipschitz/interval
bounds), `min margin > 0` by compactness, finite boxes.
Sidon ε needs: `∃ε>0 ∀ large N ∀ Sidon A⊆[1,N],
|A| ≤ √N + (2√2/3−ε)N^{1/4}` — uniformity over all sets and all N,
no finite parameter box, and the margin (`liminf d_N` over 𝒫, or
`η_N` pointwise) has no continuous extension to any compactification
where saturating sequences converge (X1 topology dilemma; QINV —
explicit modulus `ω(η)` — is open and is exactly the missing
quantitative input). A Hardy subdivision of profile space would
certify margins at limit profiles that do not determine `d_N`:
two families, same Level-W limit, `d_N→0` vs `d_N≥δ`. Local
certificates at profiles therefore certify nothing about ε.
**Kill:** triggered by non-LSC of defect. Reopen only via QINV +
a topology satisfying X1's (i)–(iii); at that point the bridge is
X1/X9, not Hardy. **Leverage 1.** The quantitative-only nature of
Hardy certificates, correctly understood, is the warning label:
finite subcover gives explicit constants *inside* a compact box and
nothing outside it; Sidon ε is entirely "outside the box"
(`N→∞`, all A).

## X8 (g) Structured-subclass exclusion: S-ray AP ↔ cyclic/Singer Sidon — PROVED template

**Sources + certification.** Collatz S-ray (`ATLAS-COVERALL.md` §5,
written proof, [S-DEF] flag): `S` has density zero (18,822 rays,
parity-pattern bijection mod `2^M`, survival forces odd-step density
`≥0.62`, Chernoff), hence **no arithmetic progression is contained
in S**; sparse-gate loophole closed at every budget tier. Sidon:
cyclic lifts satisfy `liminf d_N ≥ 1/2` (written input), so
`limsup c_N ≤ floor − 1/2`; Singer-native lag rate `λ_S(σ)=σ`
gives `d → ∫₀¹(1−σ)σ dσ = 1/6` exactly (written; measured
`0.167–0.258`). Profile class has `λ(σ)≡0` on `(0,√2)` (proved,
CLASSIFICATION §5) — first moments balance pointwise, so the
structured exclusion does **not** extend to 𝒫 by the same count.

**Bridge lemma (template, proved in both instances).** *If a
subclass is defined by exact algebraic structure (AP containment;
cyclic lift; Singer construction) then an exact counting identity
for that structure (density; lag rate λ(σ)) yields a uniform
exclusion margin (`no AP ⊆ S`; `d≥1/2`; `d=1/6`), while the generic
class (all templates near τ; 𝒫) remains open because its counting
identity is exactly tight (`λ≡0`; gate classification leaves
congruence-only charts).* Quantifiers are per-instance and proved;
the clone plan is: **enumerate structured subclasses of the generic
class, kill each by its exact identity, and check the identity is
not tight before claiming progress on the generic class.**

**Crossed vs to-prove.** Crossed: the method and its boundary —
structured exclusion is real progress (closes loopholes: sparse
gates; cyclic falsifiers of ML/OWN) and simultaneously a warning
(the tight identity `λ≡0` marks where counting stops). To-prove:
any new structured subclass on either side (e.g. Bose–Chowla/Ruzsa
lag rates — measured `d≈0.22–0.26`, exact λ uncomputed; Collatz
structured τ other than `(−1,1)`). Mechanism, not rows: both sides
exclude by *identity*, not by search; but neither instance's
identity proves the other's — plan crosses, status does not.
**Kill condition** for any claimed extension: compute the subclass
identity; if tight (λ≡0 analogue), the extension is dead on
arrival. **Cheap test:** exact lag rate for one more algebraic
Sidon family. **Leverage 6** — the only cross template with proved
instances on both sides, and it correctly predicts its own failure
mode at the generic class.

## X9 (j) Inf-margin finite-refinement lemma — PROVED (abstract); the unifying price

**Statement.** Let `K` be compact, `m : K → ℝ` a margin function,
and local certificates given by nested neighbourhoods (boxes /
cylinders / clopen cubes) with diameter → 0, a certificate at scale
`s` around `x` existing iff margin at that scale is positive.
Then: **(i)** if `m` is continuous and `m(x)>0 ∀x`, then
`inf_K m > 0` and finitely many local certificates cover K, with
size bounded by the Lebesgue number (Hardy form, X6);
**(ii)** if `∃ξ∈K` with margin `≤0` at *every* scale around ξ, then
no finite refinement cover by positive-margin leaves exists, at any
depth (Lemma B form: `2^c−3^{o_c}<0 ∀c`, Lean-certified instance);
**(iii)** pointwise positivity without continuity/compactness gives
neither finiteness nor uniformity — uniformity must then come from
diagonal splicing over sequences, with no explicit constant
(Sidon form: per-family `liminf d_N>0` ⟺ uniform δ by
diagonalization, δ non-explicit; explicit δ needs QINV).

**Instantiations and certification.** Hardy: (i) with explicit
margin, exact scripts, dim-3 done. Lemma B: (ii), Lean exit 0,
standard axioms, PR #73 draft. Atlas: (i) with `K=X_C`,
`m=r(τ)` radius function — equivalence written (X1), `inf r>0`
open and strictly stronger than cover-all (X6); ML-SHRINK is the
(ii)-candidate at `ξ=(−1,1)` for the shrink margin `1−α*(τ)`.
Sidon: (iii), classification written + scalar Lean; ML/OWN is
`inf margin > 0` over 𝒫, B′ is the compactness/completeness
hypothesis, QINV is the explicit Lebesgue number. GRH C5 (X4) is a
false friend of (i): dimension margin `(1−16ε)D` is not a cover
margin. Determinant budget (X3) is an attempt to *manufacture* a
margin function (`log det`) with integrality playing the role of
`inf m ≥ 0` discreteness.

**Explanation vs premise.** This is the one cross bridge that is an
explanation, not shared premise: Hardy subdivision succeeds, Lemma B
refinement fails, atlas cover-all is equivalent to pointwise
positivity, and Sidon ε is uniformity without a compact space —
all four are the same theorem read at different regularity of `m`.
It predicts exactly what each front owes: Hardy owes nothing more
in dim 3 (margin computed); Lemma B owes witness supply (ξ per
parent); atlas owes `r(τ)>0 ∀τ` or one ξ with margin ≤0 at all
scales; Sidon owes `inf margin>0` over 𝒫 plus B′, and cannot borrow
(i) because its `m` is not continuous on any compactification (X7).

**Crossed:** the abstract lemma and the pricing of every front in
inf-margin units. **To-prove:** each instantiation's margin
positivity/negativity — unchanged, uncrossed, honestly labelled.
**Kill condition:** none for the abstract lemma (proved); per
instantiation, the kill conditions of X1/X2/X6/X7. **Cheap test:**
for any new "compactness/cover/budget" proposal, demand `K`, `m`,
regularity of `m`, and which of (i)/(ii)/(iii) is claimed; proposals
that cannot answer are name collisions. **Leverage 7** — highest in
the family because it is the only bridge that *decides* other
bridges (X1, X4, X6, X7 are its corollaries/kills).

## X10 (k) Centering identity ↔ three-defect identity — PROPOSED, low

**Sources.** A1 centering `R(y)=∫₁^y E_q(t)/t²dt − c_{d,q}` exact
(scan candidate 1, classical). Sidon three-defect identity
`M[1+a(k−1)/H]−k² = 2MD+MV+B(2k+B)`, boxcar form
`c_N = 1−d_N−v_N+o(1)`, `η_N = d_N+(v_N−budget)+e_N` (written +
scalar Lean). **Bridge lemma (architecture):** *identity first,
one-sided defect bound second* — in both, the main term cancels
exactly (`c_{d,q}`; `budget+floor=1`) leaving a signed/one-sided
defect whose sign decides the theorem (Landau: `R≤y^{β−1}` excludes
zeros; Sidon: both summands `≥0`, corner iff both vanish).
**Crossed:** proof architecture and the discipline that the
centering constant must be exact, not asymptotic — a wrong `c`
destroys the sign argument on both sides (cf. χ=1 Spec false as
stated, X5). **To-prove / not crossed:** any actual bound; the
defects are unrelated quantities (prime remainder vs missing
differences), no map between `E_q` and `D,V`. Explanation: shared
premise (exact accounting), not mechanism. **Kill:** any claim
beyond architecture. **Cheap test:** none needed; statement audit
already done in X5. **Leverage 3.**

## X11 (n) Joint-vs-one-sided spurious optimum: Sidon JCO ↔ Collatz two arms — PROPOSED

**Sources.** Sidon combined certificate
(`leapfrog2/front2-combined-certificate/`): reflection-averaging
fails, covering inequality bilinear in (kernel, boundary), fixed-γ
feasible set non-convex, one-sided relaxation has spurious
`inf γ=0`; JCO joint concentration-ownership no stronger than
scalar ML until separated (referee correction binding). Collatz:
paths are joint objects `e₁~w`; gate-inclusive shrink
`(t+1)/2^k` after paying gate `c=(2t+1)/3` is spurious progress —
max gate already paid (`LOWCOST.md` §1, written); arm 1 is the hard
arm, per-a coverage decays in `a`.
**Bridge lemma (warning form, both instances proved-written):**
*optimizing one side of a joint constraint while relaxing the other
produces a spurious optimum (`γ=0`; `o(t)` post-gate shrink) that
certifies nothing about the joint problem; the exact joint
constraint (bilinear covering; max-over-gates with first-gate
decomposition) must be pinned before any optimization.* 
**Crossed:** the failure mode and its diagnostic (check whether the
relaxation's optimum is attained at a joint-feasible point; both
sides: no). **Not crossed:** any feasible point, constant, or
certificate; kernel/boundary bilinearity ≠ gate max. Mechanism:
shared *anti*-mechanism — a proved way proofs die on both fronts.
**Kill:** any transfer of optima/constants. **Cheap test:** for any
new one-sided bound on either front, exhibit the joint-feasibility
check before reporting. **Leverage 4.**

## X12 (i) E3/E4 summable budget ↔ O-8 gate budget — KILLED

**Source.** Scan candidate 4: simultaneous twist family
`∃(θ_{ℓ,ι}) ∀ℓ,ι`, summable allowances
`Σ(β_ℓ+v_ℓ(C_D))log ℓ ≤ faB³/(mk)`, common normalization absorbing
local gains. Target: O-8 threshold step
`∀c admitted, Below(Vc) → Q P c` (assumed, not pinned) and common
budget `R=Kw`. **Kill:** quantifier architecture only
(`∃ family ∀ places`, summable error, common scalar) — Collatz side
already has this shape; no lemma crosses, no O-8 obligation is
discharged or even restated more sharply. Selmer-length descent ≠
descent-first payment, crystalline defects ≠ paid-gate cost
(scan kills) apply verbatim. **Leverage 1.** Reopen only if O-8's
pinned form turns out to need a summability statement over gates —
currently it needs a threshold implication, a different quantifier
shape entirely.

---

## Counts and top leverage

**12 bridges: 2 proved (X8 template, X9 abstract lemma),
5 proposed (X3, X5, X6, X10, X11), 5 killed (X1, X2, X4, X7, X12).**
No bridge solves or discharges a target obligation today; the two
proved items are a template with proved instances and an abstract
pricing lemma. That is the honest cross-slice yield, consistent
with bridges-1000 killing this slice hardest.

Top leverage, in order:
1. **X9 (7)** — inf-margin lemma; decides X1/X4/X6/X7, prices atlas
   (`inf r(τ)`), ML-SHRINK (margin ≤0 at all scales at `(−1,1)`),
   ML/OWN (`inf margin>0` over 𝒫), Hardy (margin computed).
2. **X3 (6)** — autocorrelation-determinant encoding; only proposed
   bridge with a concrete candidate and a cheap numeric kill test;
   priced exactly: naturality + nondegeneracy + `Ω(√N)` log-det
   deficit, else ML/OWN restated. GRH source contributes accounting
   shape only.
3. **X8 (6)** — structured-subclass exclusion; proved both sides,
   self-limiting at tight identities (`λ≡0`).
4. **X6 (5)** — quantitative Lebesgue number for the atlas; converts
   cover-all existence into a priced certificate, dies cleanly if
   ML-SHRINK obstruction holds.
5. **X5 (4) / X11 (4)** — Landau centering for the χ=1 correction
   (direction-reversed for truncation/Bach, killed there);
   joint-vs-one-sided spurious-optimum diagnostic.

Standing kills to enforce in synthesis: short forms ≠ short
differences; spanning translates ≠ chart cover-all; determinant of
chain ≠ Sidon determinant without X3's encoding; one-sided prime
bound ≠ one-sided descent; 𝒫-compactness ≠ profinite compactness;
endpoint saturation ≠ Lemma B obstruction; Hardy subcover ≠ Sidon ε.
