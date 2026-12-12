# Spiciest Lean statement in every scientific field

Sven, Dec 11 2026, 20:03 CST: *"give me a list of the spiciest lean statement of
every scientific field"* — then: *"Sven vibes first need matrix."*

One row per field: the single statement that, pinned exactly in Lean, would
change the most downstream. Machine-readable version: [`matrix.csv`](matrix.csv)
(22 fields). Validator: `python3 validate_matrix.py`.

## Labels — no fake equivalence

- **OPEN** — nobody knows; a Lean proof or disproof is new mathematics/science.
- **VERIFIED** — theorem, *inside its stated model/hypotheses*. Where the model
  is not the world, the row says so: theorem in model ≠ claim about nature.
- **CLAIM** — asserted (numerics, empirics, unrefereed, or full generality)
  without a proof that covers the stated scope.
- **Lean readiness**: `now` = definable in Lean today with finite/elementary
  objects; `model-only` = the finite/ODE model is definable now, the empirical
  bridge is not a theorem; `definitions-needed` = definition-first work is the
  real target (Alpöge lesson: right definition, skeleton falls).
- **Upstairs coordinates** (symmetry / curvature / budget / reflection, plus
  spectrum/scale where needed) are *search heuristics* — which shadow the
  statement casts — **not established equivalences** between fields. A shared
  coordinate is a candidate bridge with a promotion test (an exact lemma),
  never a result. Clone inherits proof plan, never proof status.

## The matrix

| Field | Spiciest statement (exact scope) | Status | Lean | Lev | Falsifier | Upstairs |
|---|---|---|---|---|---|---|
| Number theory | GRH: every nontrivial zero ρ of every Dirichlet L(s,χ) has Re ρ = 1/2 | OPEN | definitions-needed | 5 | one zero off the line | symmetry > spectrum |
| Dynamics | Collatz: ∀ n>0, ∃ k, T^k(n)=1 | OPEN | now | 5 | one orbit never reaching 1 | budget > reflection |
| Logic/set theory | Projective determinacy: every projective game on Baire space is determined | OPEN (large cardinals ⇒ it; ZFC alone doesn't decide) | definitions-needed | 3 | projective undetermined set | reflection > symmetry |
| Geometry/topology | Smooth 4D Poincaré: homotopy S⁴ ⇒ diffeomorphic to S⁴ | OPEN (exotic-sphere reports = CLAIM) | definitions-needed | 4 | one exotic S⁴ | curvature > symmetry |
| Algebraic geometry | Hodge: every rational Hodge class is algebraic | OPEN | definitions-needed | 4 | non-algebraic Hodge class | symmetry > reflection |
| Analysis/PDE | 3D Navier–Stokes: smooth finite-energy data ⇒ global smooth solution | OPEN | definitions-needed | 4 | finite-time blow-up | budget > curvature |
| Probability | KPZ universality: broad 1D growth class, 1:2:3 scaling ⇒ KPZ fixed point | CLAIM in generality; VERIFIED solvable models | definitions-needed | 3 | model in class, wrong exponents/limit | scale > symmetry |
| Computer science | P ≠ NP: SAT ∉ P | OPEN | definitions-needed | 5 | poly-time SAT algorithm | budget > reflection |
| Quantum information | Quantum PCP: constant-precision local-Hamiltonian ground energy is QMA-hard | OPEN | definitions-needed | 4 | poly quantum approximation algorithm | budget > symmetry |
| Physics/QFT | Yang–Mills existence + mass gap Δ>0 | OPEN | definitions-needed (definition is the problem) | 5 | no such theory, or gap = 0 | symmetry > budget |
| Physics/gravity | Weak cosmic censorship, generic data: no naked singularity from infinity | OPEN, formulation-dependent | definitions-needed | 4 | generic naked singularity | curvature > budget |
| Condensed matter | 2D Hubbard, half-filling, ∀ U>0: long-range AF order | OPEN (numerics CLAIM) | model-only | 4 | disordered/spin-liquid ground state | symmetry > budget |
| Chemistry | Stability of matter: E_N ≥ −C·N | VERIFIED (Lieb–Thirring, model) | definitions-needed | 3 | none in model; failure indicts model | budget > symmetry |
| Biology | Eigen error threshold: μ > ln σ / L ⇒ master frequency → 0 | VERIFIED in model; CLAIM empirical | model-only | 3 | heredity above threshold, no repair | budget > reflection |
| Neuroscience | Hopfield capacity α_c ≈ 0.138 retrieval threshold | VERIFIED-ish in model; CLAIM for brains | model-only | 3 | retrieval ≫ α_c in model | budget > reflection |
| Medicine/epidemiology | SIR threshold: R₀s₀<1 ⇒ epidemic dies; >1 ⇒ wave | VERIFIED in model; CLAIM per pathogen | model-only | 3 | spread at measured R₀s₀<1, no heterogeneity | budget > scale |
| Economics/game theory | Shapley stochastic-game value: unique fixed point of Shapley operator + contraction error bound | VERIFIED (1953), formalizable now | now | 5 | none — contraction forbids two fixed points | reflection > budget |
| Climate/Earth | Energy balance: ΔT = F/\|λ\| at equilibrium, λ<0 | VERIFIED in model; λ for Earth is CLAIM/empirical | model-only | 3 | measured λ ≥ 0 or strongly state-dependent | budget > curvature |
| Astronomy | KAM stability islands: open set of 3-body data bounded forever | VERIFIED under hypotheses; Solar-System Gyr claim = CLAIM | definitions-needed | 3 | ejection kills the claim, not KAM | curvature > symmetry |
| Ecology | May: σ√(nC) > d ⇒ random community a.s. unstable | VERIFIED in model; CLAIM ecosystems | model-only | 2 | stable complex ecosystems without structure | budget > symmetry |
| Engineering/control | Small-gain: γ₁γ₂<1 ⇒ feedback interconnection stable | VERIFIED under hypotheses | definitions-needed | 3 | none inside hypotheses | reflection > budget |
| Language/learning | Gold: superfinite class not identifiable from positive data in the limit | VERIFIED in model | model-only | 2 | none in model; children indict data assumptions | reflection > budget |

## Reading the vibes

1. **Budget is the dominant upstairs coordinate** (primary in 10/22 rows, 11 counting KPZ scale/budget):
   Collatz survivors, P vs NP, Navier–Stokes blow-up, stability of matter,
   error threshold, epidemic threshold, climate λ. Downstairs these look
   unrelated; upstairs each asks whether a finite budget controls an
   infinite wrapping. That is a *candidate* bridge family, not an equivalence:
   promotion test = one exact lemma transporting a budget bound between two
   rows (e.g. contraction error bound → stochastic-game value is already
   proved; budget lemma Collatz↔Navier–Stokes would be new).
2. **Reflection rows are where self-reference is load-bearing**: determinacy,
   Shapley fixed point, small-gain feedback, Gold limit, Hopfield fixed
   points. Hofstadter loop with a gain condition: reflection + budget < 1
   converges (Shapley, small-gain); reflection without budget diverges or is
   undecidable (Gold, determinacy). Exact, checkable, already half in Lean.
3. **Definitions-needed rows are Alpöge rows**: Yang–Mills, Hodge, GRH,
   cosmic censorship. The spicy move is not attacking the proof; it is
   pinning the definition so the statement is even statable. Statement-first
   is the deliverable; proof status stays OPEN.
4. **Model-only rows are the honest-science rows**: SIR, climate EBM, Eigen,
   Hopfield, May. Lean can certify the model theorem completely (PURE inside
   the model) and that certification says *nothing* about the world until an
   empirical bridge lemma — measured parameters, heterogeneity bounds — is
   supplied. Label both halves or the row is fake.

## Lean-now shortlist (leverage × readiness)

1. **Shapley stochastic-game value** (economics, VERIFIED, now, lev 5) —
   already cooking: finite minimax → contraction → checkable error bound,
   two-state dynamic matching pennies values 2/3 and 2. Compound into the
   4.5+ MathEconLib contribution.
2. **Collatz** (dynamics, OPEN, now, lev 5) — statement trivially pinned;
   222-survivor budget is the live frontier, clock/license lever next.
3. **Model-only finite rows** (Eigen, Hopfield, SIR, May, Gold) — each is a
   finite/ODE theorem Lean can close completely; cheap PURE rows that clone
   the threshold/budget proof plan across fields. Plan clones, status earned
   per row.
4. **Definition-pinning rows** (Yang–Mills, Hodge, quantum PCP, P≠NP) —
   statement layer only, exact scope, no proof claim; the fc
   OptimizationConstants playbook applied to science.

## Kill list

- Any row re-labeled VERIFIED because the model theorem is proved while the
  empirical claim rides along silently.
- Upstairs-coordinate matches presented as equivalences without an exact
  bridge lemma and a named promotion test.
- Attacking proof before definition on definitions-needed rows.
- Registry farming model-only rows as if they were field-level results.

*Synthesis only. No theorem proved here, no external action. Status labels as
of Dec 11, 2026; exotic-sphere and Hubbard-order claims are unrefereed/numerical
and labeled CLAIM accordingly.*
