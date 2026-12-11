# Ranked 1,000 concrete tests — scoreboard

Source: Sven's ranked table (2026-12-10), committed verbatim as `RANKED-1000-TESTS.csv`.
1,000 rows: 800 Collatz / 100 Sidon / 100 Hardy. 100 research targets x 10 ways to attack each.
That is 100 research targets with 10 attacks each, NOT 1,000 independent proof ideas.

## Step 0 — verification (2026-12-10)

- Rows: 1,000 (ranks 1-1000 contiguous, no duplicate experiment IDs).
- Lanes: 800 Collatz / 100 Sidon / 100 Hardy. Targets: 100, exactly 10 methods each.
- Families: 10 x 100 rows. Task types: 740 prove/reduce, 170 certification/experiment, 90 falsify/bound.
- Waves: 24 handpicked (Wave 1) / 94 high-leverage (Wave 2) / 124 follow-on (Wave 3) / 758 exploratory (Wave 4).
- Every row has a procedure, an acceptance gate, evidence to retain, and a heuristic score (0 rows missing).
- Discrepancies from the stated 800/100/100: none.

## Waves

- Wave 1 — Handpicked (ranks 1-24, chosen by Sven). Wave 2 — High leverage (94). Wave 3 — Follow-on (124). Wave 4 — Exploratory (758).

## Rules

- This PR is the record. Results land as PR edits/comments. No Markdown hand-offs outside the PR. No merge without Sven's tap.
- Certification level is labeled per result and never blurred: Lean-checked (exit 0, standard axioms, zero sorry) / computational (exact arithmetic, re-runnable scripts) / written-only.
- First three (ranks 1-3) run first — the committed matrix diagnostic: is the Markov matrix buying proof progress or just a better search?
- After the first three: PROBABILISTIC SEARCH, not rank order. Sample tests with probability proportional to estimated leverage (heuristic score); each test is a pull on its target; a test that pays off raises its target's priority, one that fails lowers it (bandit loop over the 100 targets). Cherry-picking IS the method. The scoreboard records prior (heuristic score) + posterior (observed payoff) per target; the honed (posterior) target ranking is a deliverable alongside the scoreboard.
- No new repos. No Palomar / formal-conjectures / conjectures.io / external actions.

## Matrix verdict (first three: C2-0302, C1-0401, C8-0304)

VERDICT (2026-12-10, all three done): the matrix is buying a better search and sounder machinery, but NOT proof progress against the live proof obligation. C2-0302 (Rank 1, the decisive test): gate PASS (vacuous) / proof progress FAIL — 269/269 literal live intersections, but all through the trivial one-halving chart (true of every even integer); on every refinement that would matter, 0/269: no rank-paid witness, no two-arm discharge, 162/269 miss every nontrivial chart. The only nontrivial chart that hits is 10+81t (107/269, the six-step inverse climb, parents with j≡1 mod 9), and its witnesses land outside S and outside the rank — structurally, no chart can yield m≡10 mod 144 for B≡10 mod 144, and m/B ≥ 0.368 vs the 1/1769481 threshold. No live Q(B) is discharged by the charts. C1-0401 (Rank 2): PASS with a flagged vacuous clause — minimal guard EMPTY, 0/8,638 pilot destinations hit, obstruction mod 729; the guard machinery correctly refuses a misleading rule, but certifies no subprogression (reconstruction caveat stands: the (5,7) word and target class 18920+19683v were reconstructed from the row’s numbers + pilot data and need parent confirmation). C8-0304 (Rank 3): PASS (Lean-checked) — the checker rejects a dropped child at policy + child-set levels, 352/352 battery; the certificate machinery is sound, but it gates the machinery, not the obligation. Bottom line: just a better search, so far — the 222 survivors remain undischarged by any chart. Next: tighten the C2-0302 gate (require nontrivial chart + rank-paid witness or two-arm joint meeting) before any re-run; under that gate this test fails 0/269. Reconstruction caveat: the row underdetermines the test — the (5,7) word (EOOOEOEEOEEE, φ(x) = (243x+694)/4096, domain x ≡ 14 mod 4096) and the target class (18920+19683v) were reconstructed from the row’s numbers + the 16-step pilot data (m2-pairs16.json coverage matches the PIN’s 25,241/65,536 exactly); neither "14+196608t" nor "reversed (5,7)" is locatable elsewhere in the workspace. The parent should confirm the reconstruction, especially the target class and that the misleading rule’s claim is destination coverage (not termination or S-membership). If a different single target class was meant, the pullback solver takes it as a one-line change.

## Meta-test (recursive Markov over the battery)

Sven's addition (2026-12-10): meta-test the battery. Run the recursive Markov sampler over the 1,000 tests (sample by leverage, update V recursively from outcomes, meta-policy updates the update rule) and measure whether the target ranking sharpens — does the posterior concentrate on a few high-value targets as the sampler runs? Identify tests that don't discriminate (always pass, always fail, or uncorrelated with payoff) and flag them for pruning or fixing. The battery is validated by whether the recursive search over it converges to a honed ranking. If the ranking doesn't sharpen, that is a finding about the battery, not just the targets, and will be reported as such. The meta-test result (is the battery a good instrument? which tests discriminate?) is a deliverable alongside the scoreboard and the honed ranking. The Markov-chain search coordinator owns the sampler/policy machinery; coordination is via the parent agent (the ranked-1000-tests coordinator cannot reach it directly).

Meta-test dry run (SIMULATION, 2026-12-10, burner e8fdd1e8 — no real outcomes yet): harness `meta_test.py` (modes prior / simulate / live) in `~/workspace/collatz/ranked-1000-tests/meta-test/` with `META-TEST.md`, `dry_run_results.json` (200 pulls), `long_sim_results.json` (1,000 pulls). Prior: entropy 4.5825 nats (max 4.6052), top-10 mass 0.1413, effective N 95.61 — a nearly flat prior. Signal arm (true rates from prior Betas) sharpens monotonically at 1,000 pulls (H 4.5247, top-10 0.1807, effN 85.89) while the null arm (rate 0.5 everywhere) stays flat (H 4.5812, top-10 0.1354, effN 95.50); corr(observed pass rate, true rate) = 0.749. Calibration finding: even a genuinely informative battery sharpens slowly (200 pulls move entropy only −0.014 nats, 1,000 pulls only −0.058) — no battery verdict is meaningful before ~500 pulls. Live status: 0 real outcomes consumed; ranks 1–3 still running; nothing invented.

## Next target: exact fingerprint lemma for live parents

Sven's naming (2026-12-10): the next target is the exact fingerprint lemma for live parents — the missing lemma that would let the Sidon counting theorem cross via the Samotij-to-Collatz container bridge. Prioritized in the probabilistic search: the tests that attack it (container-encoding / fingerprint tests) are weighted at the top of the sampling, ahead of heuristic order. Their prior heuristic scores are low (12–17), so this is a deliberate override of the prior by Sven's naming, not a consequence of the scores. The 19 tests: the Container fingerprint target (C6-0501–C6-0510; ranks 846–851, 940–942) and the Fingerprint encoding method rows (C6-0306 rank 602, C6-0106 rank 744, C6-1006 rank 751, C6-0206 rank 812, C6-0606 rank 822, C6-0406 rank 842, C6-0706 rank 856, C6-0806 rank 863, C6-0906 rank 870). Hypothesis (Container fingerprint): encode unresolved parents as small fingerprints with auditable containers; gate: injective or bounded-fiber encoding, plus explicit container size. Reporting on this target explicitly is a standing item; the fingerprint lemma's status (proved / open) is tracked here. Status: OPEN — all 10 Container fingerprint tests FAIL (computational, 2026-12-10, burner 09dfc1c2). The lemma is falsified for every definition on the table via an exact trichotomy: C1/C2 (local) fail with β_max = 0 (container vacuous, R = N = 269); C3 (funnel) holds with β = 1 but the object is wrong (all 24,531 survivor pairs conflict; uniqueness fails — every pair shares ≥3 meetings, median 6, max 161). No definition is simultaneously local, survivor-independent, and bounded-multiplicity. C6-0509 proves no function of measured features can determine survivor/paid status (2 full-feature collisions with opposite outcomes). Untested: C4 (shared-blocker) was named but never implemented — the concrete next step. The container bridge remains proposed, not crossed (see Bridges).

## Bridges — a clone inherits the proof plan, never the proof status

Rule: for each bridge, record which hypotheses crossed and which still need proving on the far side.
- All-child Bellman rule — REAL bridge. Exact transition certificate + lower ranks on every child = proof by induction. Crossed: the induction structure (a certified transition + rank decrease on all children discharges the parent). Still to prove on the far side: the per-case certificates themselves (each transition's exactness and each child's rank decrease) — the bridge is the rule, not the instances.
- Samotij-to-Collatz container bridge — PROPOSED until the fingerprint lemma exists. Crossed (from Sidon): the container-encoding proof plan (greedy max-degree encoding, Lemma 3.1; dyadic iteration, Lemma 3.2; the counting bound as a product of binomials). Still to prove on the far side: the exact fingerprint lemma for live parents (an injective or bounded-fiber encoding of unresolved parents with an explicit container size) — plus the Collatz replacement for the C4-free/uniqueness step (two parents can meet at many affine points; the container bound R = 2n/(σs) depends on that uniqueness). Until the fingerprint lemma is proved, the container idea is a proposed bridge, not a crossed one. Update (2026-12-10): the 10 Container fingerprint tests ran and all FAIL (computational); the trichotomy above is the precise failure point; C4 (shared-blocker) is the untested next step.

## Per-target prior / posterior (100 targets)

Prior = heuristic score (estimated leverage) across the target's 10 methods. Posterior = observed payoff, updated as tests run (payoff raises priority, failure lowers it). Sorted by prior max, then prior mean.

| Target | Lane | Family | Prior max | Prior mean | Run | Posterior payoff | Status |
|---|---|---|---:|---:|---:|---|---|
| Minimal guard of z=14+196608t | Collatz | Robust Markov policy | 27 | 26.6 | 1/10 | 1/1 pass (vacuous clause — no subprogression certified) | running — 1/10 done |
| Rank-two sequence | Collatz | Robust Markov policy | 27 | 26.6 | 0/10 | — | pending |
| Exact cylinder image | Collatz | Robust Markov policy | 27 | 26.6 | 0/10 | — | pending |
| Guard refinement without new words | Collatz | Robust Markov policy | 27 | 26.6 | 0/10 | — | pending |
| Gate-free row certificates | Collatz | Principia residual and rank | 27 | 26.0 | 0/10 | — | pending |
| Exact Residual11 pin | Collatz | Principia residual and rank | 27 | 26.0 | 0/10 | — | pending |
| Exact rank-paid adjacent subfamily | Collatz | Principia residual and rank | 26 | 25.0 | 0/10 | — | pending |
| Certified adaptive split | Collatz | Robust Markov policy | 25 | 24.6 | 0/10 | — | pending |
| Worst-child Bellman sweep | Collatz | Robust Markov policy | 25 | 24.6 | 0/10 | — | pending |
| Live intersection of depth-two charts | Collatz | Principia residual and rank | 25 | 24.0 | 1/10 | 1/1 gate pass (vacuous — 0/269 proof progress) | running — 1/10 done |
| Upper-arm late payment | Collatz | Principia residual and rank | 25 | 24.0 | 0/10 | — | pending |
| Wallet paid interval | Collatz | Principia residual and rank | 25 | 24.0 | 0/10 | — | pending |
| Crosswalk PP-0008 | Collatz | Principia residual and rank | 25 | 24.0 | 0/10 | — | pending |
| Complement trap | Collatz | Robust Markov policy | 24 | 23.6 | 0/10 | — | pending |
| Smallest rejected action | Collatz | Robust Markov policy | 24 | 23.6 | 0/10 | — | pending |
| Counterexample j=640 | Collatz | Principia residual and rank | 24 | 23.0 | 0/10 | — | pending |
| Partial-row pruning | Collatz | Principia residual and rank | 24 | 23.0 | 0/10 | — | pending |
| Safe row pruning | Collatz | Robust Markov policy | 23 | 22.6 | 0/10 | — | pending |
| No-time-growth policy | Collatz | Robust Markov policy | 23 | 22.6 | 0/10 | — | pending |
| Cutoff invariance test | Collatz | Principia residual and rank | 23 | 22.0 | 0/10 | — | pending |
| Proof object schema | Collatz | Certification and research assurance | 22 | 21.4 | 0/10 | — | pending |
| Failure certificate export | Collatz | Certification and research assurance | 22 | 21.4 | 0/10 | — | pending |
| Exact provenance registry | Collatz | Certification and research assurance | 22 | 21.4 | 0/10 | — | pending |
| Exhaustive guard verifier | Collatz | Certification and research assurance | 21 | 20.4 | 0/10 | — | pending |
| Recursive Jacobi state | Hardy | Moment atlas and Gaussian stationary points | 20 | 19.9 | 0/10 | — | pending |
| Polynomial selector | Hardy | Moment atlas and Gaussian stationary points | 20 | 19.9 | 0/10 | — | pending |
| Joint reflection sums | Sidon | Mirrored endpoint and middle rigidity | 20 | 19.8 | 0/10 | — | pending |
| Two-move policy regression | Collatz | Certification and research assurance | 20 | 19.4 | 1/10 | 1/1 pass (Lean-checked) | running — 1/10 done |
| Independent checker equivalence | Collatz | Certification and research assurance | 20 | 19.4 | 0/10 | — | pending |
| Positive versus zero starts | Collatz | Certification and research assurance | 20 | 19.4 | 0/10 | — | pending |
| Mixed-adic cylinder coverage | Collatz | Inverse orbits and arithmetic debt | 19 | 18.9 | 0/10 | — | pending |
| Scalar reflection cap barrier | Sidon | Mirrored endpoint and middle rigidity | 19 | 18.8 | 0/10 | — | pending |
| 8/9 contraction siblings | Collatz | One-halving and compensated exits | 19 | 18.7 | 0/10 | — | pending |
| Iterated bridge termination | Collatz | One-halving and compensated exits | 19 | 18.7 | 0/10 | — | pending |
| One-halving equivalence fidelity | Collatz | One-halving and compensated exits | 19 | 18.7 | 0/10 | — | pending |
| Exact-depth boundary | Collatz | One-halving and compensated exits | 19 | 18.7 | 0/10 | — | pending |
| Global rank feasibility | Collatz | Descent profiles and structural ranks | 19 | 18.5 | 0/10 | — | pending |
| Machine arithmetic audit | Collatz | Certification and research assurance | 19 | 18.4 | 0/10 | — | pending |
| Deduplicate normalized traces | Collatz | Certification and research assurance | 19 | 18.4 | 0/10 | — | pending |
| Compact nonsaddle exclusion | Hardy | Moment atlas and Gaussian stationary points | 18 | 17.9 | 0/10 | — | pending |
| All-odd debt frontier | Collatz | Inverse orbits and arithmetic debt | 18 | 17.9 | 0/10 | — | pending |
| Unequal-length predecessor atlas | Collatz | Inverse orbits and arithmetic debt | 18 | 17.9 | 0/10 | — | pending |
| Degree-12 survivor atlas | Hardy | Moment atlas and Gaussian stationary points | 18 | 17.9 | 0/10 | — | pending |
| Boundary branch transfer | Hardy | Moment atlas and Gaussian stationary points | 18 | 17.9 | 0/10 | — | pending |
| Moment / objective bridge | Hardy | Moment atlas and Gaussian stationary points | 18 | 17.9 | 0/10 | — | pending |
| Two-atom versus one-atom summit | Hardy | Moment atlas and Gaussian stationary points | 18 | 17.9 | 0/10 | — | pending |
| Mirror-error injection | Sidon | Mirrored endpoint and middle rigidity | 18 | 17.8 | 0/10 | — | pending |
| Three-mark transport | Sidon | Mirrored endpoint and middle rigidity | 18 | 17.8 | 0/10 | — | pending |
| Minimum-width saturation inverse | Sidon | Mirrored endpoint and middle rigidity | 18 | 17.8 | 0/10 | — | pending |
| Bound amplification | Sidon | Mirrored endpoint and middle rigidity | 18 | 17.8 | 0/10 | — | pending |
| Restart map admissibility | Collatz | One-halving and compensated exits | 18 | 17.7 | 0/10 | — | pending |
| Compensated block inequality | Collatz | One-halving and compensated exits | 18 | 17.7 | 0/10 | — | pending |
| Unbounded delayed contraction | Collatz | One-halving and compensated exits | 18 | 17.7 | 0/10 | — | pending |
| One-halving changing reference | Collatz | One-halving and compensated exits | 18 | 17.7 | 0/10 | — | pending |
| Exit-word complement | Collatz | One-halving and compensated exits | 18 | 17.7 | 0/10 | — | pending |
| Multi-coordinate rank | Collatz | Descent profiles and structural ranks | 18 | 17.5 | 0/10 | — | pending |
| Certificate obstruction versus divergence | Collatz | Descent profiles and structural ranks | 18 | 17.5 | 0/10 | — | pending |
| Sound stopping condition | Collatz | Certification and research assurance | 18 | 17.4 | 0/10 | — | pending |
| Gamma reference subtraction | Hardy | Moment atlas and Gaussian stationary points | 17 | 16.9 | 0/10 | — | pending |
| Minimum predecessor function | Collatz | Inverse orbits and arithmetic debt | 17 | 16.9 | 0/10 | — | pending |
| 3-adic shadow obstruction | Collatz | Inverse orbits and arithmetic debt | 17 | 16.9 | 0/10 | — | pending |
| Offset envelope equivalence | Collatz | Inverse orbits and arithmetic debt | 17 | 16.9 | 0/10 | — | pending |
| Higher-order interval arithmetic | Hardy | Moment atlas and Gaussian stationary points | 17 | 16.9 | 0/10 | — | pending |
| Suffix-memory obstruction | Hardy | Moment atlas and Gaussian stationary points | 17 | 16.9 | 0/10 | — | pending |
| Lattice hole location | Sidon | Mirrored endpoint and middle rigidity | 17 | 16.8 | 0/10 | — | pending |
| Simultaneous lag budget | Sidon | Mirrored endpoint and middle rigidity | 17 | 16.8 | 0/10 | — | pending |
| No-return family | Collatz | One-halving and compensated exits | 17 | 16.7 | 0/10 | — | pending |
| Strong-induction base interface | Collatz | Descent profiles and structural ranks | 17 | 16.5 | 0/10 | — | pending |
| Rank-paid losses by octave | Collatz | Counting, regimes and controls | 17 | 16.4 | 0/10 | — | pending |
| Inverse parity compression | Collatz | Inverse orbits and arithmetic debt | 16 | 15.9 | 0/10 | — | pending |
| Entrance into divisible-by-three states | Collatz | Inverse orbits and arithmetic debt | 16 | 15.9 | 0/10 | — | pending |
| Lifting residue transport | Collatz | Inverse orbits and arithmetic debt | 16 | 15.9 | 0/10 | — | pending |
| Prior-art boundary | Collatz | Inverse orbits and arithmetic debt | 16 | 15.9 | 0/10 | — | pending |
| Low-entropy coherent offsets | Sidon | Mirrored endpoint and middle rigidity | 16 | 15.8 | 0/10 | — | pending |
| Singer insertion follow-through | Sidon | Mirrored endpoint and middle rigidity | 16 | 15.8 | 0/10 | — | pending |
| Whole-prefix obstruction | Collatz | Descent profiles and structural ranks | 16 | 15.5 | 0/10 | — | pending |
| Smaller-companion return | Collatz | Descent profiles and structural ranks | 16 | 15.5 | 0/10 | — | pending |
| Nonstrict moves and strict checkpoints | Collatz | Descent profiles and structural ranks | 16 | 15.5 | 0/10 | — | pending |
| Structural predecessor competition | Collatz | Descent profiles and structural ranks | 16 | 15.5 | 0/10 | — | pending |
| Cutoff-stable valuation partitions | Collatz | Descent profiles and structural ranks | 16 | 15.5 | 0/10 | — | pending |
| Octave exponent audit | Collatz | Counting, regimes and controls | 16 | 15.4 | 0/10 | — | pending |
| Deterministic coverage accounting | Collatz | Counting, regimes and controls | 16 | 15.4 | 0/10 | — | pending |
| First climb cumulative growth | Collatz | Descent profiles and structural ranks | 15 | 14.5 | 0/10 | — | pending |
| Density-to-block transfer | Collatz | Counting, regimes and controls | 15 | 14.4 | 0/10 | — | pending |
| Adversarial control rows | Collatz | Counting, regimes and controls | 15 | 14.4 | 0/10 | — | pending |
| Affine graph fibre product | Collatz | Representations and bridge structures | 14 | 13.5 | 0/10 | — | pending |
| Proof-complexity separation | Collatz | Representations and bridge structures | 14 | 13.5 | 0/10 | — | pending |
| Conflict hypergraph degree | Collatz | Counting, regimes and controls | 14 | 13.4 | 0/10 | — | pending |
| Container fingerprint | Collatz | Counting, regimes and controls | 14 | 13.4 | 10/10 | 0/10 pass (all fail; trichotomy + C4 next step) | done — lemma OPEN |
| Conditional model calibration | Collatz | Counting, regimes and controls | 14 | 13.4 | 0/10 | — | pending |
| Compressed atlas suffix | Collatz | Counting, regimes and controls | 14 | 13.4 | 0/10 | — | pending |
| Outlier-clock tail | Collatz | Counting, regimes and controls | 14 | 13.4 | 0/10 | — | pending |
| Profinite closure gap | Collatz | Representations and bridge structures | 13 | 12.5 | 0/10 | — | pending |
| Directed chart monoid | Collatz | Representations and bridge structures | 13 | 12.5 | 0/10 | — | pending |
| Scale covariance | Collatz | Representations and bridge structures | 13 | 12.5 | 0/10 | — | pending |
| Endpoint reparameterization | Collatz | Representations and bridge structures | 13 | 12.5 | 0/10 | — | pending |
| Parity-word pumping | Collatz | Representations and bridge structures | 13 | 12.5 | 0/10 | — | pending |
| Semigroup normal form | Collatz | Representations and bridge structures | 12 | 11.5 | 0/10 | — | pending |
| Collatz cycle zeta limit | Collatz | Representations and bridge structures | 11 | 10.5 | 0/10 | — | pending |
| Directed obstruction homology | Collatz | Representations and bridge structures | 11 | 10.5 | 0/10 | — | pending |

## Per-row scoreboard (1,000 rows)

| Rank | ID | Lane | Target | Method | Heuristic | Status | Result | Evidence |
|---:|---|---|---|---|---:|---|---|---|
| 1 | C2-0302 | Collatz | Live intersection of depth-two charts | Affine CRT intersection | 25 | PASS (vacuous) / proof progress FAIL | 269/269 literal hits (all trivial halving); 0/269 rank-paid, 0/269 two-arm; 162/269 miss every nontrivial chart | C2-0302/C2-0302-REPORT.md |
| 2 | C1-0401 | Collatz | Minimal guard of z=14+196608t | Residue-bit preimage | 27 | PASS (vacuous clause flagged) | Minimal guard EMPTY; 0/8,638 pilot destinations hit; obstruction mod 729; uncovered t ≡ 0 (mod 27), witness t=0 (z=14, child 1) | C1-0401/REPORT.md |
| 3 | C8-0304 | Collatz | Two-move policy regression | Adversarial mutation | 20 | PASS (Lean-checked) | All slopes/clocks audited, no admissions; every mutation breaks its check; dropped child rejected at policy + child-set levels; 352/352 exact-arithmetic battery | C8-0304/REPORT.md |
| 4 | C8-0201 | Collatz | Independent checker equivalence | Lean theorem pin | 18 | pending | — | — |
| 5 | C2-0808 | Collatz | Upper-arm late payment | Logical weakening check | 23 | pending | — | — |
| 6 | C1-0808 | Collatz | Certified adaptive split | Minimal bad partition | 24 | pending | — | — |
| 7 | C2-0504 | Collatz | Gate-free row certificates | Gate-free meeting | 27 | pending | — | — |
| 8 | C1-0510 | Collatz | Rank-two sequence | Packed trace replay | 25 | pending | — | — |
| 9 | C1-0903 | Collatz | Complement trap | Trap dual | 23 | pending | — | — |
| 10 | S-0104 | Sidon | Joint reflection sums | Multiscale window overlap | 20 | pending | — | — |
| 11 | H-0208 | Hardy | Compact nonsaddle exclusion | Regular compact atlas | 18 | pending | — | — |
| 12 | C4-0504 | Collatz | 8/9 contraction siblings | Inverse detour | 19 | pending | — | — |
| 13 | C6-0101 | Collatz | Octave exponent audit | Held-out octave fit | 16 | pending | — | — |
| 14 | C2-0706 | Collatz | Wallet paid interval | Finite paid wallet | 25 | pending | — | — |
| 15 | C3-0203 | Collatz | All-odd debt frontier | Shifted-coordinate factorization | 18 | pending | — | — |
| 16 | S-0305 | Sidon | Mirror-error injection | Endpoint-error transport | 16 | pending | — | — |
| 17 | H-0305 | Hardy | Gamma reference subtraction | Mandatory reference component | 17 | pending | — | — |
| 18 | C1-0707 | Collatz | Safe row pruning | Lexicographic progress | 23 | pending | — | — |
| 19 | C4-0907 | Collatz | Iterated bridge termination | Minimal failure induction | 18 | pending | — | — |
| 20 | C5-1005 | Collatz | Global rank feasibility | Negative-cycle search | 18 | pending | — | — |
| 21 | C2-0407 | Collatz | Counterexample j=640 | Adversarial membership pair | 24 | pending | — | — |
| 22 | C3-0101 | Collatz | Unequal-length predecessor atlas | CRT inverse fibre | 18 | pending | — | — |
| 23 | S-0903 | Sidon | Three-mark transport | Three-mark incidence | 18 | pending | — | — |
| 24 | H-0103 | Hardy | Degree-12 survivor atlas | Higher-order outward Taylor | 18 | pending | — | — |
| 25 | C1-0101 | Collatz | Exact cylinder image | Residue-bit preimage | 27 | pending | — | — |
| 26 | C1-0102 | Collatz | Exact cylinder image | Worst-child Bellman | 27 | pending | — | — |
| 27 | C1-0104 | Collatz | Exact cylinder image | Action subsumption | 27 | pending | — | — |
| 28 | C1-0105 | Collatz | Exact cylinder image | Decision diagram | 27 | pending | — | — |
| 29 | C1-0106 | Collatz | Exact cylinder image | Clock-cost policy | 27 | pending | — | — |
| 30 | C1-0107 | Collatz | Exact cylinder image | Lexicographic progress | 27 | pending | — | — |
| 31 | C1-0109 | Collatz | Exact cylinder image | Interval residue contraction | 27 | pending | — | — |
| 32 | C1-0402 | Collatz | Minimal guard of z=14+196608t | Worst-child Bellman | 27 | pending | — | — |
| 33 | C1-0404 | Collatz | Minimal guard of z=14+196608t | Action subsumption | 27 | pending | — | — |
| 34 | C1-0405 | Collatz | Minimal guard of z=14+196608t | Decision diagram | 27 | pending | — | — |
| 35 | C1-0406 | Collatz | Minimal guard of z=14+196608t | Clock-cost policy | 27 | pending | — | — |
| 36 | C1-0407 | Collatz | Minimal guard of z=14+196608t | Lexicographic progress | 27 | pending | — | — |
| 37 | C1-0409 | Collatz | Minimal guard of z=14+196608t | Interval residue contraction | 27 | pending | — | — |
| 38 | C1-0501 | Collatz | Rank-two sequence | Residue-bit preimage | 27 | pending | — | — |
| 39 | C1-0502 | Collatz | Rank-two sequence | Worst-child Bellman | 27 | pending | — | — |
| 40 | C1-0504 | Collatz | Rank-two sequence | Action subsumption | 27 | pending | — | — |
| 41 | C1-0505 | Collatz | Rank-two sequence | Decision diagram | 27 | pending | — | — |
| 42 | C1-0506 | Collatz | Rank-two sequence | Clock-cost policy | 27 | pending | — | — |
| 43 | C1-0507 | Collatz | Rank-two sequence | Lexicographic progress | 27 | pending | — | — |
| 44 | C1-0509 | Collatz | Rank-two sequence | Interval residue contraction | 27 | pending | — | — |
| 45 | C1-0601 | Collatz | Guard refinement without new words | Residue-bit preimage | 27 | pending | — | — |
| 46 | C1-0602 | Collatz | Guard refinement without new words | Worst-child Bellman | 27 | pending | — | — |
| 47 | C1-0604 | Collatz | Guard refinement without new words | Action subsumption | 27 | pending | — | — |
| 48 | C1-0605 | Collatz | Guard refinement without new words | Decision diagram | 27 | pending | — | — |
| 49 | C1-0606 | Collatz | Guard refinement without new words | Clock-cost policy | 27 | pending | — | — |
| 50 | C1-0607 | Collatz | Guard refinement without new words | Lexicographic progress | 27 | pending | — | — |
| 51 | C1-0609 | Collatz | Guard refinement without new words | Interval residue contraction | 27 | pending | — | — |
| 52 | C2-0102 | Collatz | Exact Residual11 pin | Affine CRT intersection | 27 | pending | — | — |
| 53 | C2-0104 | Collatz | Exact Residual11 pin | Gate-free meeting | 27 | pending | — | — |
| 54 | C2-0106 | Collatz | Exact Residual11 pin | Finite paid wallet | 27 | pending | — | — |
| 55 | C2-0107 | Collatz | Exact Residual11 pin | Adversarial membership pair | 27 | pending | — | — |
| 56 | C2-0109 | Collatz | Exact Residual11 pin | Exact residual subtraction | 27 | pending | — | — |
| 57 | C2-0502 | Collatz | Gate-free row certificates | Affine CRT intersection | 27 | pending | — | — |
| 58 | C2-0506 | Collatz | Gate-free row certificates | Finite paid wallet | 27 | pending | — | — |
| 59 | C2-0507 | Collatz | Gate-free row certificates | Adversarial membership pair | 27 | pending | — | — |
| 60 | C2-0509 | Collatz | Gate-free row certificates | Exact residual subtraction | 27 | pending | — | — |
| 61 | C1-0103 | Collatz | Exact cylinder image | Trap dual | 26 | pending | — | — |
| 62 | C1-0108 | Collatz | Exact cylinder image | Minimal bad partition | 26 | pending | — | — |
| 63 | C1-0403 | Collatz | Minimal guard of z=14+196608t | Trap dual | 26 | pending | — | — |
| 64 | C1-0408 | Collatz | Minimal guard of z=14+196608t | Minimal bad partition | 26 | pending | — | — |
| 65 | C1-0503 | Collatz | Rank-two sequence | Trap dual | 26 | pending | — | — |
| 66 | C1-0508 | Collatz | Rank-two sequence | Minimal bad partition | 26 | pending | — | — |
| 67 | C1-0603 | Collatz | Guard refinement without new words | Trap dual | 26 | pending | — | — |
| 68 | C1-0608 | Collatz | Guard refinement without new words | Minimal bad partition | 26 | pending | — | — |
| 69 | C2-0602 | Collatz | Exact rank-paid adjacent subfamily | Affine CRT intersection | 26 | pending | — | — |
| 70 | C2-0604 | Collatz | Exact rank-paid adjacent subfamily | Gate-free meeting | 26 | pending | — | — |
| 71 | C2-0606 | Collatz | Exact rank-paid adjacent subfamily | Finite paid wallet | 26 | pending | — | — |
| 72 | C2-0607 | Collatz | Exact rank-paid adjacent subfamily | Adversarial membership pair | 26 | pending | — | — |
| 73 | C2-0609 | Collatz | Exact rank-paid adjacent subfamily | Exact residual subtraction | 26 | pending | — | — |
| 74 | C1-0110 | Collatz | Exact cylinder image | Packed trace replay | 25 | pending | — | — |
| 75 | C1-0201 | Collatz | Worst-child Bellman sweep | Residue-bit preimage | 25 | pending | — | — |
| 76 | C1-0202 | Collatz | Worst-child Bellman sweep | Worst-child Bellman | 25 | pending | — | — |
| 77 | C1-0204 | Collatz | Worst-child Bellman sweep | Action subsumption | 25 | pending | — | — |
| 78 | C1-0205 | Collatz | Worst-child Bellman sweep | Decision diagram | 25 | pending | — | — |
| 79 | C1-0206 | Collatz | Worst-child Bellman sweep | Clock-cost policy | 25 | pending | — | — |
| 80 | C1-0207 | Collatz | Worst-child Bellman sweep | Lexicographic progress | 25 | pending | — | — |
| 81 | C1-0209 | Collatz | Worst-child Bellman sweep | Interval residue contraction | 25 | pending | — | — |
| 82 | C1-0410 | Collatz | Minimal guard of z=14+196608t | Packed trace replay | 25 | pending | — | — |
| 83 | C1-0610 | Collatz | Guard refinement without new words | Packed trace replay | 25 | pending | — | — |
| 84 | C1-0801 | Collatz | Certified adaptive split | Residue-bit preimage | 25 | pending | — | — |
| 85 | C1-0802 | Collatz | Certified adaptive split | Worst-child Bellman | 25 | pending | — | — |
| 86 | C1-0804 | Collatz | Certified adaptive split | Action subsumption | 25 | pending | — | — |
| 87 | C1-0805 | Collatz | Certified adaptive split | Decision diagram | 25 | pending | — | — |
| 88 | C1-0806 | Collatz | Certified adaptive split | Clock-cost policy | 25 | pending | — | — |
| 89 | C1-0807 | Collatz | Certified adaptive split | Lexicographic progress | 25 | pending | — | — |
| 90 | C1-0809 | Collatz | Certified adaptive split | Interval residue contraction | 25 | pending | — | — |
| 91 | C2-0101 | Collatz | Exact Residual11 pin | Pinned import audit | 25 | pending | — | — |
| 92 | C2-0103 | Collatz | Exact Residual11 pin | Rank ledger | 25 | pending | — | — |
| 93 | C2-0105 | Collatz | Exact Residual11 pin | Source-pruning replay | 25 | pending | — | — |
| 94 | C2-0108 | Collatz | Exact Residual11 pin | Logical weakening check | 25 | pending | — | — |
| 95 | C2-0110 | Collatz | Exact Residual11 pin | Two-kernel or clean replay | 25 | pending | — | — |
| 96 | C2-0202 | Collatz | Crosswalk PP-0008 | Affine CRT intersection | 25 | pending | — | — |
| 97 | C2-0204 | Collatz | Crosswalk PP-0008 | Gate-free meeting | 25 | pending | — | — |
| 98 | C2-0206 | Collatz | Crosswalk PP-0008 | Finite paid wallet | 25 | pending | — | — |
| 99 | C2-0207 | Collatz | Crosswalk PP-0008 | Adversarial membership pair | 25 | pending | — | — |
| 100 | C2-0209 | Collatz | Crosswalk PP-0008 | Exact residual subtraction | 25 | pending | — | — |
| 101 | C2-0304 | Collatz | Live intersection of depth-two charts | Gate-free meeting | 25 | pending | — | — |
| 102 | C2-0306 | Collatz | Live intersection of depth-two charts | Finite paid wallet | 25 | pending | — | — |
| 103 | C2-0307 | Collatz | Live intersection of depth-two charts | Adversarial membership pair | 25 | pending | — | — |
| 104 | C2-0309 | Collatz | Live intersection of depth-two charts | Exact residual subtraction | 25 | pending | — | — |
| 105 | C2-0501 | Collatz | Gate-free row certificates | Pinned import audit | 25 | pending | — | — |
| 106 | C2-0503 | Collatz | Gate-free row certificates | Rank ledger | 25 | pending | — | — |
| 107 | C2-0505 | Collatz | Gate-free row certificates | Source-pruning replay | 25 | pending | — | — |
| 108 | C2-0508 | Collatz | Gate-free row certificates | Logical weakening check | 25 | pending | — | — |
| 109 | C2-0510 | Collatz | Gate-free row certificates | Two-kernel or clean replay | 25 | pending | — | — |
| 110 | C2-0702 | Collatz | Wallet paid interval | Affine CRT intersection | 25 | pending | — | — |
| 111 | C2-0704 | Collatz | Wallet paid interval | Gate-free meeting | 25 | pending | — | — |
| 112 | C2-0707 | Collatz | Wallet paid interval | Adversarial membership pair | 25 | pending | — | — |
| 113 | C2-0709 | Collatz | Wallet paid interval | Exact residual subtraction | 25 | pending | — | — |
| 114 | C2-0802 | Collatz | Upper-arm late payment | Affine CRT intersection | 25 | pending | — | — |
| 115 | C2-0804 | Collatz | Upper-arm late payment | Gate-free meeting | 25 | pending | — | — |
| 116 | C2-0806 | Collatz | Upper-arm late payment | Finite paid wallet | 25 | pending | — | — |
| 117 | C2-0807 | Collatz | Upper-arm late payment | Adversarial membership pair | 25 | pending | — | — |
| 118 | C2-0809 | Collatz | Upper-arm late payment | Exact residual subtraction | 25 | pending | — | — |
| 119 | C1-0203 | Collatz | Worst-child Bellman sweep | Trap dual | 24 | pending | — | — |
| 120 | C1-0208 | Collatz | Worst-child Bellman sweep | Minimal bad partition | 24 | pending | — | — |
| 121 | C1-0301 | Collatz | Smallest rejected action | Residue-bit preimage | 24 | pending | — | — |
| 122 | C1-0302 | Collatz | Smallest rejected action | Worst-child Bellman | 24 | pending | — | — |
| 123 | C1-0304 | Collatz | Smallest rejected action | Action subsumption | 24 | pending | — | — |
| 124 | C1-0305 | Collatz | Smallest rejected action | Decision diagram | 24 | pending | — | — |
| 125 | C1-0306 | Collatz | Smallest rejected action | Clock-cost policy | 24 | pending | — | — |
| 126 | C1-0307 | Collatz | Smallest rejected action | Lexicographic progress | 24 | pending | — | — |
| 127 | C1-0309 | Collatz | Smallest rejected action | Interval residue contraction | 24 | pending | — | — |
| 128 | C1-0803 | Collatz | Certified adaptive split | Trap dual | 24 | pending | — | — |
| 129 | C1-0901 | Collatz | Complement trap | Residue-bit preimage | 24 | pending | — | — |
| 130 | C1-0902 | Collatz | Complement trap | Worst-child Bellman | 24 | pending | — | — |
| 131 | C1-0904 | Collatz | Complement trap | Action subsumption | 24 | pending | — | — |
| 132 | C1-0905 | Collatz | Complement trap | Decision diagram | 24 | pending | — | — |
| 133 | C1-0906 | Collatz | Complement trap | Clock-cost policy | 24 | pending | — | — |
| 134 | C1-0907 | Collatz | Complement trap | Lexicographic progress | 24 | pending | — | — |
| 135 | C1-0909 | Collatz | Complement trap | Interval residue contraction | 24 | pending | — | — |
| 136 | C2-0402 | Collatz | Counterexample j=640 | Affine CRT intersection | 24 | pending | — | — |
| 137 | C2-0404 | Collatz | Counterexample j=640 | Gate-free meeting | 24 | pending | — | — |
| 138 | C2-0406 | Collatz | Counterexample j=640 | Finite paid wallet | 24 | pending | — | — |
| 139 | C2-0409 | Collatz | Counterexample j=640 | Exact residual subtraction | 24 | pending | — | — |
| 140 | C2-0601 | Collatz | Exact rank-paid adjacent subfamily | Pinned import audit | 24 | pending | — | — |
| 141 | C2-0603 | Collatz | Exact rank-paid adjacent subfamily | Rank ledger | 24 | pending | — | — |
| 142 | C2-0605 | Collatz | Exact rank-paid adjacent subfamily | Source-pruning replay | 24 | pending | — | — |
| 143 | C2-0608 | Collatz | Exact rank-paid adjacent subfamily | Logical weakening check | 24 | pending | — | — |
| 144 | C2-0610 | Collatz | Exact rank-paid adjacent subfamily | Two-kernel or clean replay | 24 | pending | — | — |
| 145 | C2-0902 | Collatz | Partial-row pruning | Affine CRT intersection | 24 | pending | — | — |
| 146 | C2-0904 | Collatz | Partial-row pruning | Gate-free meeting | 24 | pending | — | — |
| 147 | C2-0906 | Collatz | Partial-row pruning | Finite paid wallet | 24 | pending | — | — |
| 148 | C2-0907 | Collatz | Partial-row pruning | Adversarial membership pair | 24 | pending | — | — |
| 149 | C2-0909 | Collatz | Partial-row pruning | Exact residual subtraction | 24 | pending | — | — |
| 150 | C1-0210 | Collatz | Worst-child Bellman sweep | Packed trace replay | 23 | pending | — | — |
| 151 | C1-0303 | Collatz | Smallest rejected action | Trap dual | 23 | pending | — | — |
| 152 | C1-0308 | Collatz | Smallest rejected action | Minimal bad partition | 23 | pending | — | — |
| 153 | C1-0701 | Collatz | Safe row pruning | Residue-bit preimage | 23 | pending | — | — |
| 154 | C1-0702 | Collatz | Safe row pruning | Worst-child Bellman | 23 | pending | — | — |
| 155 | C1-0704 | Collatz | Safe row pruning | Action subsumption | 23 | pending | — | — |
| 156 | C1-0705 | Collatz | Safe row pruning | Decision diagram | 23 | pending | — | — |
| 157 | C1-0706 | Collatz | Safe row pruning | Clock-cost policy | 23 | pending | — | — |
| 158 | C1-0709 | Collatz | Safe row pruning | Interval residue contraction | 23 | pending | — | — |
| 159 | C1-0810 | Collatz | Certified adaptive split | Packed trace replay | 23 | pending | — | — |
| 160 | C1-0908 | Collatz | Complement trap | Minimal bad partition | 23 | pending | — | — |
| 161 | C1-1001 | Collatz | No-time-growth policy | Residue-bit preimage | 23 | pending | — | — |
| 162 | C1-1002 | Collatz | No-time-growth policy | Worst-child Bellman | 23 | pending | — | — |
| 163 | C1-1004 | Collatz | No-time-growth policy | Action subsumption | 23 | pending | — | — |
| 164 | C1-1005 | Collatz | No-time-growth policy | Decision diagram | 23 | pending | — | — |
| 165 | C1-1006 | Collatz | No-time-growth policy | Clock-cost policy | 23 | pending | — | — |
| 166 | C1-1007 | Collatz | No-time-growth policy | Lexicographic progress | 23 | pending | — | — |
| 167 | C1-1009 | Collatz | No-time-growth policy | Interval residue contraction | 23 | pending | — | — |
| 168 | C2-0201 | Collatz | Crosswalk PP-0008 | Pinned import audit | 23 | pending | — | — |
| 169 | C2-0203 | Collatz | Crosswalk PP-0008 | Rank ledger | 23 | pending | — | — |
| 170 | C2-0205 | Collatz | Crosswalk PP-0008 | Source-pruning replay | 23 | pending | — | — |
| 171 | C2-0208 | Collatz | Crosswalk PP-0008 | Logical weakening check | 23 | pending | — | — |
| 172 | C2-0210 | Collatz | Crosswalk PP-0008 | Two-kernel or clean replay | 23 | pending | — | — |
| 173 | C2-0301 | Collatz | Live intersection of depth-two charts | Pinned import audit | 23 | pending | — | — |
| 174 | C2-0303 | Collatz | Live intersection of depth-two charts | Rank ledger | 23 | pending | — | — |
| 175 | C2-0305 | Collatz | Live intersection of depth-two charts | Source-pruning replay | 23 | pending | — | — |
| 176 | C2-0308 | Collatz | Live intersection of depth-two charts | Logical weakening check | 23 | pending | — | — |
| 177 | C2-0310 | Collatz | Live intersection of depth-two charts | Two-kernel or clean replay | 23 | pending | — | — |
| 178 | C2-0701 | Collatz | Wallet paid interval | Pinned import audit | 23 | pending | — | — |
| 179 | C2-0703 | Collatz | Wallet paid interval | Rank ledger | 23 | pending | — | — |
| 180 | C2-0705 | Collatz | Wallet paid interval | Source-pruning replay | 23 | pending | — | — |
| 181 | C2-0708 | Collatz | Wallet paid interval | Logical weakening check | 23 | pending | — | — |
| 182 | C2-0710 | Collatz | Wallet paid interval | Two-kernel or clean replay | 23 | pending | — | — |
| 183 | C2-0801 | Collatz | Upper-arm late payment | Pinned import audit | 23 | pending | — | — |
| 184 | C2-0803 | Collatz | Upper-arm late payment | Rank ledger | 23 | pending | — | — |
| 185 | C2-0805 | Collatz | Upper-arm late payment | Source-pruning replay | 23 | pending | — | — |
| 186 | C2-0810 | Collatz | Upper-arm late payment | Two-kernel or clean replay | 23 | pending | — | — |
| 187 | C2-1002 | Collatz | Cutoff invariance test | Affine CRT intersection | 23 | pending | — | — |
| 188 | C2-1004 | Collatz | Cutoff invariance test | Gate-free meeting | 23 | pending | — | — |
| 189 | C2-1006 | Collatz | Cutoff invariance test | Finite paid wallet | 23 | pending | — | — |
| 190 | C2-1007 | Collatz | Cutoff invariance test | Adversarial membership pair | 23 | pending | — | — |
| 191 | C2-1009 | Collatz | Cutoff invariance test | Exact residual subtraction | 23 | pending | — | — |
| 192 | C1-0310 | Collatz | Smallest rejected action | Packed trace replay | 22 | pending | — | — |
| 193 | C1-0703 | Collatz | Safe row pruning | Trap dual | 22 | pending | — | — |
| 194 | C1-0708 | Collatz | Safe row pruning | Minimal bad partition | 22 | pending | — | — |
| 195 | C1-0910 | Collatz | Complement trap | Packed trace replay | 22 | pending | — | — |
| 196 | C1-1003 | Collatz | No-time-growth policy | Trap dual | 22 | pending | — | — |
| 197 | C1-1008 | Collatz | No-time-growth policy | Minimal bad partition | 22 | pending | — | — |
| 198 | C2-0401 | Collatz | Counterexample j=640 | Pinned import audit | 22 | pending | — | — |
| 199 | C2-0403 | Collatz | Counterexample j=640 | Rank ledger | 22 | pending | — | — |
| 200 | C2-0405 | Collatz | Counterexample j=640 | Source-pruning replay | 22 | pending | — | — |
| 201 | C2-0408 | Collatz | Counterexample j=640 | Logical weakening check | 22 | pending | — | — |
| 202 | C2-0410 | Collatz | Counterexample j=640 | Two-kernel or clean replay | 22 | pending | — | — |
| 203 | C2-0901 | Collatz | Partial-row pruning | Pinned import audit | 22 | pending | — | — |
| 204 | C2-0903 | Collatz | Partial-row pruning | Rank ledger | 22 | pending | — | — |
| 205 | C2-0905 | Collatz | Partial-row pruning | Source-pruning replay | 22 | pending | — | — |
| 206 | C2-0908 | Collatz | Partial-row pruning | Logical weakening check | 22 | pending | — | — |
| 207 | C2-0910 | Collatz | Partial-row pruning | Two-kernel or clean replay | 22 | pending | — | — |
| 208 | C8-0102 | Collatz | Proof object schema | Certificate grammar | 22 | pending | — | — |
| 209 | C8-0103 | Collatz | Proof object schema | Reference implementation | 22 | pending | — | — |
| 210 | C8-0104 | Collatz | Proof object schema | Adversarial mutation | 22 | pending | — | — |
| 211 | C8-0105 | Collatz | Proof object schema | Round-trip encoding | 22 | pending | — | — |
| 212 | C8-0107 | Collatz | Proof object schema | Cross-head gate | 22 | pending | — | — |
| 213 | C8-0108 | Collatz | Proof object schema | Boundary fixture suite | 22 | pending | — | — |
| 214 | C8-0110 | Collatz | Proof object schema | Separate certificate status | 22 | pending | — | — |
| 215 | C8-0502 | Collatz | Failure certificate export | Certificate grammar | 22 | pending | — | — |
| 216 | C8-0503 | Collatz | Failure certificate export | Reference implementation | 22 | pending | — | — |
| 217 | C8-0504 | Collatz | Failure certificate export | Adversarial mutation | 22 | pending | — | — |
| 218 | C8-0505 | Collatz | Failure certificate export | Round-trip encoding | 22 | pending | — | — |
| 219 | C8-0507 | Collatz | Failure certificate export | Cross-head gate | 22 | pending | — | — |
| 220 | C8-0508 | Collatz | Failure certificate export | Boundary fixture suite | 22 | pending | — | — |
| 221 | C8-0510 | Collatz | Failure certificate export | Separate certificate status | 22 | pending | — | — |
| 222 | C8-0702 | Collatz | Exact provenance registry | Certificate grammar | 22 | pending | — | — |
| 223 | C8-0703 | Collatz | Exact provenance registry | Reference implementation | 22 | pending | — | — |
| 224 | C8-0704 | Collatz | Exact provenance registry | Adversarial mutation | 22 | pending | — | — |
| 225 | C8-0705 | Collatz | Exact provenance registry | Round-trip encoding | 22 | pending | — | — |
| 226 | C8-0707 | Collatz | Exact provenance registry | Cross-head gate | 22 | pending | — | — |
| 227 | C8-0708 | Collatz | Exact provenance registry | Boundary fixture suite | 22 | pending | — | — |
| 228 | C8-0710 | Collatz | Exact provenance registry | Separate certificate status | 22 | pending | — | — |
| 229 | C1-0710 | Collatz | Safe row pruning | Packed trace replay | 21 | pending | — | — |
| 230 | C1-1010 | Collatz | No-time-growth policy | Packed trace replay | 21 | pending | — | — |
| 231 | C2-1001 | Collatz | Cutoff invariance test | Pinned import audit | 21 | pending | — | — |
| 232 | C2-1003 | Collatz | Cutoff invariance test | Rank ledger | 21 | pending | — | — |
| 233 | C2-1005 | Collatz | Cutoff invariance test | Source-pruning replay | 21 | pending | — | — |
| 234 | C2-1008 | Collatz | Cutoff invariance test | Logical weakening check | 21 | pending | — | — |
| 235 | C2-1010 | Collatz | Cutoff invariance test | Two-kernel or clean replay | 21 | pending | — | — |
| 236 | C8-0402 | Collatz | Exhaustive guard verifier | Certificate grammar | 21 | pending | — | — |
| 237 | C8-0403 | Collatz | Exhaustive guard verifier | Reference implementation | 21 | pending | — | — |
| 238 | C8-0404 | Collatz | Exhaustive guard verifier | Adversarial mutation | 21 | pending | — | — |
| 239 | C8-0405 | Collatz | Exhaustive guard verifier | Round-trip encoding | 21 | pending | — | — |
| 240 | C8-0407 | Collatz | Exhaustive guard verifier | Cross-head gate | 21 | pending | — | — |
| 241 | C8-0408 | Collatz | Exhaustive guard verifier | Boundary fixture suite | 21 | pending | — | — |
| 242 | C8-0410 | Collatz | Exhaustive guard verifier | Separate certificate status | 21 | pending | — | — |
| 243 | C8-0101 | Collatz | Proof object schema | Lean theorem pin | 20 | pending | — | — |
| 244 | C8-0106 | Collatz | Proof object schema | Minimal proof replay | 20 | pending | — | — |
| 245 | C8-0109 | Collatz | Proof object schema | Compact witness escrow | 20 | pending | — | — |
| 246 | C8-0202 | Collatz | Independent checker equivalence | Certificate grammar | 20 | pending | — | — |
| 247 | C8-0203 | Collatz | Independent checker equivalence | Reference implementation | 20 | pending | — | — |
| 248 | C8-0204 | Collatz | Independent checker equivalence | Adversarial mutation | 20 | pending | — | — |
| 249 | C8-0205 | Collatz | Independent checker equivalence | Round-trip encoding | 20 | pending | — | — |
| 250 | C8-0207 | Collatz | Independent checker equivalence | Cross-head gate | 20 | pending | — | — |
| 251 | C8-0208 | Collatz | Independent checker equivalence | Boundary fixture suite | 20 | pending | — | — |
| 252 | C8-0210 | Collatz | Independent checker equivalence | Separate certificate status | 20 | pending | — | — |
| 253 | C8-0302 | Collatz | Two-move policy regression | Certificate grammar | 20 | pending | — | — |
| 254 | C8-0303 | Collatz | Two-move policy regression | Reference implementation | 20 | pending | — | — |
| 255 | C8-0305 | Collatz | Two-move policy regression | Round-trip encoding | 20 | pending | — | — |
| 256 | C8-0307 | Collatz | Two-move policy regression | Cross-head gate | 20 | pending | — | — |
| 257 | C8-0308 | Collatz | Two-move policy regression | Boundary fixture suite | 20 | pending | — | — |
| 258 | C8-0310 | Collatz | Two-move policy regression | Separate certificate status | 20 | pending | — | — |
| 259 | C8-0501 | Collatz | Failure certificate export | Lean theorem pin | 20 | pending | — | — |
| 260 | C8-0506 | Collatz | Failure certificate export | Minimal proof replay | 20 | pending | — | — |
| 261 | C8-0509 | Collatz | Failure certificate export | Compact witness escrow | 20 | pending | — | — |
| 262 | C8-0602 | Collatz | Positive versus zero starts | Certificate grammar | 20 | pending | — | — |
| 263 | C8-0603 | Collatz | Positive versus zero starts | Reference implementation | 20 | pending | — | — |
| 264 | C8-0604 | Collatz | Positive versus zero starts | Adversarial mutation | 20 | pending | — | — |
| 265 | C8-0605 | Collatz | Positive versus zero starts | Round-trip encoding | 20 | pending | — | — |
| 266 | C8-0607 | Collatz | Positive versus zero starts | Cross-head gate | 20 | pending | — | — |
| 267 | C8-0608 | Collatz | Positive versus zero starts | Boundary fixture suite | 20 | pending | — | — |
| 268 | C8-0610 | Collatz | Positive versus zero starts | Separate certificate status | 20 | pending | — | — |
| 269 | C8-0701 | Collatz | Exact provenance registry | Lean theorem pin | 20 | pending | — | — |
| 270 | C8-0706 | Collatz | Exact provenance registry | Minimal proof replay | 20 | pending | — | — |
| 271 | C8-0709 | Collatz | Exact provenance registry | Compact witness escrow | 20 | pending | — | — |
| 272 | H-0502 | Hardy | Recursive Jacobi state | Backward recurrence folding | 20 | pending | — | — |
| 273 | H-0503 | Hardy | Recursive Jacobi state | Higher-order outward Taylor | 20 | pending | — | — |
| 274 | H-0504 | Hardy | Recursive Jacobi state | Jacobi singular policy | 20 | pending | — | — |
| 275 | H-0505 | Hardy | Recursive Jacobi state | Mandatory reference component | 20 | pending | — | — |
| 276 | H-0506 | Hardy | Recursive Jacobi state | Directed saddle determinant | 20 | pending | — | — |
| 277 | H-0507 | Hardy | Recursive Jacobi state | Chebyshev width screen | 20 | pending | — | — |
| 278 | H-0508 | Hardy | Recursive Jacobi state | Regular compact atlas | 20 | pending | — | — |
| 279 | H-0509 | Hardy | Recursive Jacobi state | Boundary blow-up | 20 | pending | — | — |
| 280 | H-0510 | Hardy | Recursive Jacobi state | Objective dominance cutoff | 20 | pending | — | — |
| 281 | H-0902 | Hardy | Polynomial selector | Backward recurrence folding | 20 | pending | — | — |
| 282 | H-0903 | Hardy | Polynomial selector | Higher-order outward Taylor | 20 | pending | — | — |
| 283 | H-0904 | Hardy | Polynomial selector | Jacobi singular policy | 20 | pending | — | — |
| 284 | H-0905 | Hardy | Polynomial selector | Mandatory reference component | 20 | pending | — | — |
| 285 | H-0906 | Hardy | Polynomial selector | Directed saddle determinant | 20 | pending | — | — |
| 286 | H-0907 | Hardy | Polynomial selector | Chebyshev width screen | 20 | pending | — | — |
| 287 | H-0908 | Hardy | Polynomial selector | Regular compact atlas | 20 | pending | — | — |
| 288 | H-0909 | Hardy | Polynomial selector | Boundary blow-up | 20 | pending | — | — |
| 289 | H-0910 | Hardy | Polynomial selector | Objective dominance cutoff | 20 | pending | — | — |
| 290 | S-0101 | Sidon | Joint reflection sums | Reflected-window variance | 20 | pending | — | — |
| 291 | S-0102 | Sidon | Joint reflection sums | Sum-slot gap dual | 20 | pending | — | — |
| 292 | S-0103 | Sidon | Joint reflection sums | Three-mark incidence | 20 | pending | — | — |
| 293 | S-0106 | Sidon | Joint reflection sums | Extremal configuration falsification | 20 | pending | — | — |
| 294 | S-0107 | Sidon | Joint reflection sums | Robust planted blocks | 20 | pending | — | — |
| 295 | S-0108 | Sidon | Joint reflection sums | Second-moment capacity | 20 | pending | — | — |
| 296 | S-0109 | Sidon | Joint reflection sums | Same-modulus replacement | 20 | pending | — | — |
| 297 | S-0110 | Sidon | Joint reflection sums | Directed optimization witness | 20 | pending | — | — |
| 298 | C3-0301 | Collatz | Mixed-adic cylinder coverage | CRT inverse fibre | 19 | pending | — | — |
| 299 | C3-0302 | Collatz | Mixed-adic cylinder coverage | Odd-budget branch-and-bound | 19 | pending | — | — |
| 300 | C3-0303 | Collatz | Mixed-adic cylinder coverage | Shifted-coordinate factorization | 19 | pending | — | — |
| 301 | C3-0304 | Collatz | Mixed-adic cylinder coverage | 3-adic capacity bound | 19 | pending | — | — |
| 302 | C3-0305 | Collatz | Mixed-adic cylinder coverage | Dominance envelope | 19 | pending | — | — |
| 303 | C3-0306 | Collatz | Mixed-adic cylinder coverage | Backward affine recurrence | 19 | pending | — | — |
| 304 | C3-0308 | Collatz | Mixed-adic cylinder coverage | Asynchronous coupling | 19 | pending | — | — |
| 305 | C3-0309 | Collatz | Mixed-adic cylinder coverage | Costed integer lattice search | 19 | pending | — | — |
| 306 | C3-0310 | Collatz | Mixed-adic cylinder coverage | Classical comparison | 19 | pending | — | — |
| 307 | C4-0101 | Collatz | One-halving equivalence fidelity | Valuation stratification | 19 | pending | — | — |
| 308 | C4-0102 | Collatz | One-halving equivalence fidelity | CRT concatenation | 19 | pending | — | — |
| 309 | C4-0104 | Collatz | One-halving equivalence fidelity | Inverse detour | 19 | pending | — | — |
| 310 | C4-0105 | Collatz | One-halving equivalence fidelity | Block grammar | 19 | pending | — | — |
| 311 | C4-0106 | Collatz | One-halving equivalence fidelity | Symmetric reversal of arms | 19 | pending | — | — |
| 312 | C4-0108 | Collatz | One-halving equivalence fidelity | Shortest-trace lower bound | 19 | pending | — | — |
| 313 | C4-0109 | Collatz | One-halving equivalence fidelity | Family pump | 19 | pending | — | — |
| 314 | C4-0110 | Collatz | One-halving equivalence fidelity | Complement classifier | 19 | pending | — | — |
| 315 | C4-0501 | Collatz | 8/9 contraction siblings | Valuation stratification | 19 | pending | — | — |
| 316 | C4-0502 | Collatz | 8/9 contraction siblings | CRT concatenation | 19 | pending | — | — |
| 317 | C4-0505 | Collatz | 8/9 contraction siblings | Block grammar | 19 | pending | — | — |
| 318 | C4-0506 | Collatz | 8/9 contraction siblings | Symmetric reversal of arms | 19 | pending | — | — |
| 319 | C4-0508 | Collatz | 8/9 contraction siblings | Shortest-trace lower bound | 19 | pending | — | — |
| 320 | C4-0509 | Collatz | 8/9 contraction siblings | Family pump | 19 | pending | — | — |
| 321 | C4-0510 | Collatz | 8/9 contraction siblings | Complement classifier | 19 | pending | — | — |
| 322 | C4-0801 | Collatz | Exact-depth boundary | Valuation stratification | 19 | pending | — | — |
| 323 | C4-0802 | Collatz | Exact-depth boundary | CRT concatenation | 19 | pending | — | — |
| 324 | C4-0804 | Collatz | Exact-depth boundary | Inverse detour | 19 | pending | — | — |
| 325 | C4-0805 | Collatz | Exact-depth boundary | Block grammar | 19 | pending | — | — |
| 326 | C4-0806 | Collatz | Exact-depth boundary | Symmetric reversal of arms | 19 | pending | — | — |
| 327 | C4-0808 | Collatz | Exact-depth boundary | Shortest-trace lower bound | 19 | pending | — | — |
| 328 | C4-0809 | Collatz | Exact-depth boundary | Family pump | 19 | pending | — | — |
| 329 | C4-0810 | Collatz | Exact-depth boundary | Complement classifier | 19 | pending | — | — |
| 330 | C4-0901 | Collatz | Iterated bridge termination | Valuation stratification | 19 | pending | — | — |
| 331 | C4-0902 | Collatz | Iterated bridge termination | CRT concatenation | 19 | pending | — | — |
| 332 | C4-0904 | Collatz | Iterated bridge termination | Inverse detour | 19 | pending | — | — |
| 333 | C4-0905 | Collatz | Iterated bridge termination | Block grammar | 19 | pending | — | — |
| 334 | C4-0906 | Collatz | Iterated bridge termination | Symmetric reversal of arms | 19 | pending | — | — |
| 335 | C4-0908 | Collatz | Iterated bridge termination | Shortest-trace lower bound | 19 | pending | — | — |
| 336 | C4-0909 | Collatz | Iterated bridge termination | Family pump | 19 | pending | — | — |
| 337 | C4-0910 | Collatz | Iterated bridge termination | Complement classifier | 19 | pending | — | — |
| 338 | C5-1001 | Collatz | Global rank feasibility | Affine potential synthesis | 19 | pending | — | — |
| 339 | C5-1002 | Collatz | Global rank feasibility | Lexicographic valuation rank | 19 | pending | — | — |
| 340 | C5-1004 | Collatz | Global rank feasibility | Induction family choice | 19 | pending | — | — |
| 341 | C5-1006 | Collatz | Global rank feasibility | Worst-case drift | 19 | pending | — | — |
| 342 | C5-1009 | Collatz | Global rank feasibility | Boundary layer analysis | 19 | pending | — | — |
| 343 | C5-1010 | Collatz | Global rank feasibility | Proof-rank versus numerical rank | 19 | pending | — | — |
| 344 | C8-0401 | Collatz | Exhaustive guard verifier | Lean theorem pin | 19 | pending | — | — |
| 345 | C8-0406 | Collatz | Exhaustive guard verifier | Minimal proof replay | 19 | pending | — | — |
| 346 | C8-0409 | Collatz | Exhaustive guard verifier | Compact witness escrow | 19 | pending | — | — |
| 347 | C8-0802 | Collatz | Machine arithmetic audit | Certificate grammar | 19 | pending | — | — |
| 348 | C8-0803 | Collatz | Machine arithmetic audit | Reference implementation | 19 | pending | — | — |
| 349 | C8-0804 | Collatz | Machine arithmetic audit | Adversarial mutation | 19 | pending | — | — |
| 350 | C8-0805 | Collatz | Machine arithmetic audit | Round-trip encoding | 19 | pending | — | — |
| 351 | C8-0807 | Collatz | Machine arithmetic audit | Cross-head gate | 19 | pending | — | — |
| 352 | C8-0808 | Collatz | Machine arithmetic audit | Boundary fixture suite | 19 | pending | — | — |
| 353 | C8-0810 | Collatz | Machine arithmetic audit | Separate certificate status | 19 | pending | — | — |
| 354 | C8-0902 | Collatz | Deduplicate normalized traces | Certificate grammar | 19 | pending | — | — |
| 355 | C8-0903 | Collatz | Deduplicate normalized traces | Reference implementation | 19 | pending | — | — |
| 356 | C8-0904 | Collatz | Deduplicate normalized traces | Adversarial mutation | 19 | pending | — | — |
| 357 | C8-0905 | Collatz | Deduplicate normalized traces | Round-trip encoding | 19 | pending | — | — |
| 358 | C8-0907 | Collatz | Deduplicate normalized traces | Cross-head gate | 19 | pending | — | — |
| 359 | C8-0908 | Collatz | Deduplicate normalized traces | Boundary fixture suite | 19 | pending | — | — |
| 360 | C8-0910 | Collatz | Deduplicate normalized traces | Separate certificate status | 19 | pending | — | — |
| 361 | H-0501 | Hardy | Recursive Jacobi state | Fixed polynomial separation | 19 | pending | — | — |
| 362 | H-0901 | Hardy | Polynomial selector | Fixed polynomial separation | 19 | pending | — | — |
| 363 | S-0401 | Sidon | Scalar reflection cap barrier | Reflected-window variance | 19 | pending | — | — |
| 364 | S-0402 | Sidon | Scalar reflection cap barrier | Sum-slot gap dual | 19 | pending | — | — |
| 365 | S-0403 | Sidon | Scalar reflection cap barrier | Three-mark incidence | 19 | pending | — | — |
| 366 | S-0404 | Sidon | Scalar reflection cap barrier | Multiscale window overlap | 19 | pending | — | — |
| 367 | S-0406 | Sidon | Scalar reflection cap barrier | Extremal configuration falsification | 19 | pending | — | — |
| 368 | S-0407 | Sidon | Scalar reflection cap barrier | Robust planted blocks | 19 | pending | — | — |
| 369 | S-0408 | Sidon | Scalar reflection cap barrier | Second-moment capacity | 19 | pending | — | — |
| 370 | S-0409 | Sidon | Scalar reflection cap barrier | Same-modulus replacement | 19 | pending | — | — |
| 371 | S-0410 | Sidon | Scalar reflection cap barrier | Directed optimization witness | 19 | pending | — | — |
| 372 | C3-0102 | Collatz | Unequal-length predecessor atlas | Odd-budget branch-and-bound | 18 | pending | — | — |
| 373 | C3-0103 | Collatz | Unequal-length predecessor atlas | Shifted-coordinate factorization | 18 | pending | — | — |
| 374 | C3-0104 | Collatz | Unequal-length predecessor atlas | 3-adic capacity bound | 18 | pending | — | — |
| 375 | C3-0105 | Collatz | Unequal-length predecessor atlas | Dominance envelope | 18 | pending | — | — |
| 376 | C3-0106 | Collatz | Unequal-length predecessor atlas | Backward affine recurrence | 18 | pending | — | — |
| 377 | C3-0108 | Collatz | Unequal-length predecessor atlas | Asynchronous coupling | 18 | pending | — | — |
| 378 | C3-0109 | Collatz | Unequal-length predecessor atlas | Costed integer lattice search | 18 | pending | — | — |
| 379 | C3-0110 | Collatz | Unequal-length predecessor atlas | Classical comparison | 18 | pending | — | — |
| 380 | C3-0201 | Collatz | All-odd debt frontier | CRT inverse fibre | 18 | pending | — | — |
| 381 | C3-0202 | Collatz | All-odd debt frontier | Odd-budget branch-and-bound | 18 | pending | — | — |
| 382 | C3-0204 | Collatz | All-odd debt frontier | 3-adic capacity bound | 18 | pending | — | — |
| 383 | C3-0205 | Collatz | All-odd debt frontier | Dominance envelope | 18 | pending | — | — |
| 384 | C3-0206 | Collatz | All-odd debt frontier | Backward affine recurrence | 18 | pending | — | — |
| 385 | C3-0208 | Collatz | All-odd debt frontier | Asynchronous coupling | 18 | pending | — | — |
| 386 | C3-0209 | Collatz | All-odd debt frontier | Costed integer lattice search | 18 | pending | — | — |
| 387 | C3-0210 | Collatz | All-odd debt frontier | Classical comparison | 18 | pending | — | — |
| 388 | C3-0307 | Collatz | Mixed-adic cylinder coverage | Universal cylinder obstruction | 18 | pending | — | — |
| 389 | C4-0107 | Collatz | One-halving equivalence fidelity | Minimal failure induction | 18 | pending | — | — |
| 390 | C4-0201 | Collatz | Restart map admissibility | Valuation stratification | 18 | pending | — | — |
| 391 | C4-0202 | Collatz | Restart map admissibility | CRT concatenation | 18 | pending | — | — |
| 392 | C4-0204 | Collatz | Restart map admissibility | Inverse detour | 18 | pending | — | — |
| 393 | C4-0205 | Collatz | Restart map admissibility | Block grammar | 18 | pending | — | — |
| 394 | C4-0206 | Collatz | Restart map admissibility | Symmetric reversal of arms | 18 | pending | — | — |
| 395 | C4-0208 | Collatz | Restart map admissibility | Shortest-trace lower bound | 18 | pending | — | — |
| 396 | C4-0209 | Collatz | Restart map admissibility | Family pump | 18 | pending | — | — |
| 397 | C4-0210 | Collatz | Restart map admissibility | Complement classifier | 18 | pending | — | — |
| 398 | C4-0301 | Collatz | Compensated block inequality | Valuation stratification | 18 | pending | — | — |
| 399 | C4-0302 | Collatz | Compensated block inequality | CRT concatenation | 18 | pending | — | — |
| 400 | C4-0304 | Collatz | Compensated block inequality | Inverse detour | 18 | pending | — | — |
| 401 | C4-0305 | Collatz | Compensated block inequality | Block grammar | 18 | pending | — | — |
| 402 | C4-0306 | Collatz | Compensated block inequality | Symmetric reversal of arms | 18 | pending | — | — |
| 403 | C4-0308 | Collatz | Compensated block inequality | Shortest-trace lower bound | 18 | pending | — | — |
| 404 | C4-0309 | Collatz | Compensated block inequality | Family pump | 18 | pending | — | — |
| 405 | C4-0310 | Collatz | Compensated block inequality | Complement classifier | 18 | pending | — | — |
| 406 | C4-0401 | Collatz | Unbounded delayed contraction | Valuation stratification | 18 | pending | — | — |
| 407 | C4-0402 | Collatz | Unbounded delayed contraction | CRT concatenation | 18 | pending | — | — |
| 408 | C4-0404 | Collatz | Unbounded delayed contraction | Inverse detour | 18 | pending | — | — |
| 409 | C4-0405 | Collatz | Unbounded delayed contraction | Block grammar | 18 | pending | — | — |
| 410 | C4-0406 | Collatz | Unbounded delayed contraction | Symmetric reversal of arms | 18 | pending | — | — |
| 411 | C4-0408 | Collatz | Unbounded delayed contraction | Shortest-trace lower bound | 18 | pending | — | — |
| 412 | C4-0409 | Collatz | Unbounded delayed contraction | Family pump | 18 | pending | — | — |
| 413 | C4-0410 | Collatz | Unbounded delayed contraction | Complement classifier | 18 | pending | — | — |
| 414 | C4-0507 | Collatz | 8/9 contraction siblings | Minimal failure induction | 18 | pending | — | — |
| 415 | C4-0701 | Collatz | One-halving changing reference | Valuation stratification | 18 | pending | — | — |
| 416 | C4-0702 | Collatz | One-halving changing reference | CRT concatenation | 18 | pending | — | — |
| 417 | C4-0704 | Collatz | One-halving changing reference | Inverse detour | 18 | pending | — | — |
| 418 | C4-0705 | Collatz | One-halving changing reference | Block grammar | 18 | pending | — | — |
| 419 | C4-0706 | Collatz | One-halving changing reference | Symmetric reversal of arms | 18 | pending | — | — |
| 420 | C4-0708 | Collatz | One-halving changing reference | Shortest-trace lower bound | 18 | pending | — | — |
| 421 | C4-0709 | Collatz | One-halving changing reference | Family pump | 18 | pending | — | — |
| 422 | C4-0710 | Collatz | One-halving changing reference | Complement classifier | 18 | pending | — | — |
| 423 | C4-0807 | Collatz | Exact-depth boundary | Minimal failure induction | 18 | pending | — | — |
| 424 | C4-1001 | Collatz | Exit-word complement | Valuation stratification | 18 | pending | — | — |
| 425 | C4-1002 | Collatz | Exit-word complement | CRT concatenation | 18 | pending | — | — |
| 426 | C4-1004 | Collatz | Exit-word complement | Inverse detour | 18 | pending | — | — |
| 427 | C4-1005 | Collatz | Exit-word complement | Block grammar | 18 | pending | — | — |
| 428 | C4-1006 | Collatz | Exit-word complement | Symmetric reversal of arms | 18 | pending | — | — |
| 429 | C4-1008 | Collatz | Exit-word complement | Shortest-trace lower bound | 18 | pending | — | — |
| 430 | C4-1009 | Collatz | Exit-word complement | Family pump | 18 | pending | — | — |
| 431 | C4-1010 | Collatz | Exit-word complement | Complement classifier | 18 | pending | — | — |
| 432 | C5-0301 | Collatz | Multi-coordinate rank | Affine potential synthesis | 18 | pending | — | — |
| 433 | C5-0302 | Collatz | Multi-coordinate rank | Lexicographic valuation rank | 18 | pending | — | — |
| 434 | C5-0304 | Collatz | Multi-coordinate rank | Induction family choice | 18 | pending | — | — |
| 435 | C5-0306 | Collatz | Multi-coordinate rank | Worst-case drift | 18 | pending | — | — |
| 436 | C5-0309 | Collatz | Multi-coordinate rank | Boundary layer analysis | 18 | pending | — | — |
| 437 | C5-0310 | Collatz | Multi-coordinate rank | Proof-rank versus numerical rank | 18 | pending | — | — |
| 438 | C5-0701 | Collatz | Certificate obstruction versus divergence | Affine potential synthesis | 18 | pending | — | — |
| 439 | C5-0702 | Collatz | Certificate obstruction versus divergence | Lexicographic valuation rank | 18 | pending | — | — |
| 440 | C5-0704 | Collatz | Certificate obstruction versus divergence | Induction family choice | 18 | pending | — | — |
| 441 | C5-0706 | Collatz | Certificate obstruction versus divergence | Worst-case drift | 18 | pending | — | — |
| 442 | C5-0709 | Collatz | Certificate obstruction versus divergence | Boundary layer analysis | 18 | pending | — | — |
| 443 | C5-0710 | Collatz | Certificate obstruction versus divergence | Proof-rank versus numerical rank | 18 | pending | — | — |
| 444 | C5-1007 | Collatz | Global rank feasibility | Minimal-counterexample coalescence | 18 | pending | — | — |
| 445 | C5-1008 | Collatz | Global rank feasibility | Summary separation | 18 | pending | — | — |
| 446 | C8-0206 | Collatz | Independent checker equivalence | Minimal proof replay | 18 | pending | — | — |
| 447 | C8-0209 | Collatz | Independent checker equivalence | Compact witness escrow | 18 | pending | — | — |
| 448 | C8-0301 | Collatz | Two-move policy regression | Lean theorem pin | 18 | pending | — | — |
| 449 | C8-0306 | Collatz | Two-move policy regression | Minimal proof replay | 18 | pending | — | — |
| 450 | C8-0309 | Collatz | Two-move policy regression | Compact witness escrow | 18 | pending | — | — |
| 451 | C8-0601 | Collatz | Positive versus zero starts | Lean theorem pin | 18 | pending | — | — |
| 452 | C8-0606 | Collatz | Positive versus zero starts | Minimal proof replay | 18 | pending | — | — |
| 453 | C8-0609 | Collatz | Positive versus zero starts | Compact witness escrow | 18 | pending | — | — |
| 454 | C8-1002 | Collatz | Sound stopping condition | Certificate grammar | 18 | pending | — | — |
| 455 | C8-1003 | Collatz | Sound stopping condition | Reference implementation | 18 | pending | — | — |
| 456 | C8-1004 | Collatz | Sound stopping condition | Adversarial mutation | 18 | pending | — | — |
| 457 | C8-1005 | Collatz | Sound stopping condition | Round-trip encoding | 18 | pending | — | — |
| 458 | C8-1007 | Collatz | Sound stopping condition | Cross-head gate | 18 | pending | — | — |
| 459 | C8-1008 | Collatz | Sound stopping condition | Boundary fixture suite | 18 | pending | — | — |
| 460 | C8-1010 | Collatz | Sound stopping condition | Separate certificate status | 18 | pending | — | — |
| 461 | H-0102 | Hardy | Degree-12 survivor atlas | Backward recurrence folding | 18 | pending | — | — |
| 462 | H-0104 | Hardy | Degree-12 survivor atlas | Jacobi singular policy | 18 | pending | — | — |
| 463 | H-0105 | Hardy | Degree-12 survivor atlas | Mandatory reference component | 18 | pending | — | — |
| 464 | H-0106 | Hardy | Degree-12 survivor atlas | Directed saddle determinant | 18 | pending | — | — |
| 465 | H-0107 | Hardy | Degree-12 survivor atlas | Chebyshev width screen | 18 | pending | — | — |
| 466 | H-0108 | Hardy | Degree-12 survivor atlas | Regular compact atlas | 18 | pending | — | — |
| 467 | H-0109 | Hardy | Degree-12 survivor atlas | Boundary blow-up | 18 | pending | — | — |
| 468 | H-0110 | Hardy | Degree-12 survivor atlas | Objective dominance cutoff | 18 | pending | — | — |
| 469 | H-0202 | Hardy | Compact nonsaddle exclusion | Backward recurrence folding | 18 | pending | — | — |
| 470 | H-0203 | Hardy | Compact nonsaddle exclusion | Higher-order outward Taylor | 18 | pending | — | — |
| 471 | H-0204 | Hardy | Compact nonsaddle exclusion | Jacobi singular policy | 18 | pending | — | — |
| 472 | H-0205 | Hardy | Compact nonsaddle exclusion | Mandatory reference component | 18 | pending | — | — |
| 473 | H-0206 | Hardy | Compact nonsaddle exclusion | Directed saddle determinant | 18 | pending | — | — |
| 474 | H-0207 | Hardy | Compact nonsaddle exclusion | Chebyshev width screen | 18 | pending | — | — |
| 475 | H-0209 | Hardy | Compact nonsaddle exclusion | Boundary blow-up | 18 | pending | — | — |
| 476 | H-0210 | Hardy | Compact nonsaddle exclusion | Objective dominance cutoff | 18 | pending | — | — |
| 477 | H-0702 | Hardy | Boundary branch transfer | Backward recurrence folding | 18 | pending | — | — |
| 478 | H-0703 | Hardy | Boundary branch transfer | Higher-order outward Taylor | 18 | pending | — | — |
| 479 | H-0704 | Hardy | Boundary branch transfer | Jacobi singular policy | 18 | pending | — | — |
| 480 | H-0705 | Hardy | Boundary branch transfer | Mandatory reference component | 18 | pending | — | — |
| 481 | H-0706 | Hardy | Boundary branch transfer | Directed saddle determinant | 18 | pending | — | — |
| 482 | H-0707 | Hardy | Boundary branch transfer | Chebyshev width screen | 18 | pending | — | — |
| 483 | H-0708 | Hardy | Boundary branch transfer | Regular compact atlas | 18 | pending | — | — |
| 484 | H-0709 | Hardy | Boundary branch transfer | Boundary blow-up | 18 | pending | — | — |
| 485 | H-0710 | Hardy | Boundary branch transfer | Objective dominance cutoff | 18 | pending | — | — |
| 486 | H-0802 | Hardy | Moment / objective bridge | Backward recurrence folding | 18 | pending | — | — |
| 487 | H-0803 | Hardy | Moment / objective bridge | Higher-order outward Taylor | 18 | pending | — | — |
| 488 | H-0804 | Hardy | Moment / objective bridge | Jacobi singular policy | 18 | pending | — | — |
| 489 | H-0805 | Hardy | Moment / objective bridge | Mandatory reference component | 18 | pending | — | — |
| 490 | H-0806 | Hardy | Moment / objective bridge | Directed saddle determinant | 18 | pending | — | — |
| 491 | H-0807 | Hardy | Moment / objective bridge | Chebyshev width screen | 18 | pending | — | — |
| 492 | H-0808 | Hardy | Moment / objective bridge | Regular compact atlas | 18 | pending | — | — |
| 493 | H-0809 | Hardy | Moment / objective bridge | Boundary blow-up | 18 | pending | — | — |
| 494 | H-0810 | Hardy | Moment / objective bridge | Objective dominance cutoff | 18 | pending | — | — |
| 495 | H-1002 | Hardy | Two-atom versus one-atom summit | Backward recurrence folding | 18 | pending | — | — |
| 496 | H-1003 | Hardy | Two-atom versus one-atom summit | Higher-order outward Taylor | 18 | pending | — | — |
| 497 | H-1004 | Hardy | Two-atom versus one-atom summit | Jacobi singular policy | 18 | pending | — | — |
| 498 | H-1005 | Hardy | Two-atom versus one-atom summit | Mandatory reference component | 18 | pending | — | — |
| 499 | H-1006 | Hardy | Two-atom versus one-atom summit | Directed saddle determinant | 18 | pending | — | — |
| 500 | H-1007 | Hardy | Two-atom versus one-atom summit | Chebyshev width screen | 18 | pending | — | — |
| 501 | H-1008 | Hardy | Two-atom versus one-atom summit | Regular compact atlas | 18 | pending | — | — |
| 502 | H-1009 | Hardy | Two-atom versus one-atom summit | Boundary blow-up | 18 | pending | — | — |
| 503 | H-1010 | Hardy | Two-atom versus one-atom summit | Objective dominance cutoff | 18 | pending | — | — |
| 504 | S-0105 | Sidon | Joint reflection sums | Endpoint-error transport | 18 | pending | — | — |
| 505 | S-0201 | Sidon | Minimum-width saturation inverse | Reflected-window variance | 18 | pending | — | — |
| 506 | S-0202 | Sidon | Minimum-width saturation inverse | Sum-slot gap dual | 18 | pending | — | — |
| 507 | S-0203 | Sidon | Minimum-width saturation inverse | Three-mark incidence | 18 | pending | — | — |
| 508 | S-0204 | Sidon | Minimum-width saturation inverse | Multiscale window overlap | 18 | pending | — | — |
| 509 | S-0206 | Sidon | Minimum-width saturation inverse | Extremal configuration falsification | 18 | pending | — | — |
| 510 | S-0207 | Sidon | Minimum-width saturation inverse | Robust planted blocks | 18 | pending | — | — |
| 511 | S-0208 | Sidon | Minimum-width saturation inverse | Second-moment capacity | 18 | pending | — | — |
| 512 | S-0209 | Sidon | Minimum-width saturation inverse | Same-modulus replacement | 18 | pending | — | — |
| 513 | S-0210 | Sidon | Minimum-width saturation inverse | Directed optimization witness | 18 | pending | — | — |
| 514 | S-0301 | Sidon | Mirror-error injection | Reflected-window variance | 18 | pending | — | — |
| 515 | S-0302 | Sidon | Mirror-error injection | Sum-slot gap dual | 18 | pending | — | — |
| 516 | S-0303 | Sidon | Mirror-error injection | Three-mark incidence | 18 | pending | — | — |
| 517 | S-0304 | Sidon | Mirror-error injection | Multiscale window overlap | 18 | pending | — | — |
| 518 | S-0306 | Sidon | Mirror-error injection | Extremal configuration falsification | 18 | pending | — | — |
| 519 | S-0307 | Sidon | Mirror-error injection | Robust planted blocks | 18 | pending | — | — |
| 520 | S-0308 | Sidon | Mirror-error injection | Second-moment capacity | 18 | pending | — | — |
| 521 | S-0309 | Sidon | Mirror-error injection | Same-modulus replacement | 18 | pending | — | — |
| 522 | S-0310 | Sidon | Mirror-error injection | Directed optimization witness | 18 | pending | — | — |
| 523 | S-0901 | Sidon | Three-mark transport | Reflected-window variance | 18 | pending | — | — |
| 524 | S-0902 | Sidon | Three-mark transport | Sum-slot gap dual | 18 | pending | — | — |
| 525 | S-0904 | Sidon | Three-mark transport | Multiscale window overlap | 18 | pending | — | — |
| 526 | S-0906 | Sidon | Three-mark transport | Extremal configuration falsification | 18 | pending | — | — |
| 527 | S-0907 | Sidon | Three-mark transport | Robust planted blocks | 18 | pending | — | — |
| 528 | S-0908 | Sidon | Three-mark transport | Second-moment capacity | 18 | pending | — | — |
| 529 | S-0909 | Sidon | Three-mark transport | Same-modulus replacement | 18 | pending | — | — |
| 530 | S-0910 | Sidon | Three-mark transport | Directed optimization witness | 18 | pending | — | — |
| 531 | S-1001 | Sidon | Bound amplification | Reflected-window variance | 18 | pending | — | — |
| 532 | S-1002 | Sidon | Bound amplification | Sum-slot gap dual | 18 | pending | — | — |
| 533 | S-1003 | Sidon | Bound amplification | Three-mark incidence | 18 | pending | — | — |
| 534 | S-1004 | Sidon | Bound amplification | Multiscale window overlap | 18 | pending | — | — |
| 535 | S-1006 | Sidon | Bound amplification | Extremal configuration falsification | 18 | pending | — | — |
| 536 | S-1007 | Sidon | Bound amplification | Robust planted blocks | 18 | pending | — | — |
| 537 | S-1008 | Sidon | Bound amplification | Second-moment capacity | 18 | pending | — | — |
| 538 | S-1009 | Sidon | Bound amplification | Same-modulus replacement | 18 | pending | — | — |
| 539 | S-1010 | Sidon | Bound amplification | Directed optimization witness | 18 | pending | — | — |
| 540 | C3-0107 | Collatz | Unequal-length predecessor atlas | Universal cylinder obstruction | 17 | pending | — | — |
| 541 | C3-0207 | Collatz | All-odd debt frontier | Universal cylinder obstruction | 17 | pending | — | — |
| 542 | C3-0401 | Collatz | Minimum predecessor function | CRT inverse fibre | 17 | pending | — | — |
| 543 | C3-0402 | Collatz | Minimum predecessor function | Odd-budget branch-and-bound | 17 | pending | — | — |
| 544 | C3-0403 | Collatz | Minimum predecessor function | Shifted-coordinate factorization | 17 | pending | — | — |
| 545 | C3-0404 | Collatz | Minimum predecessor function | 3-adic capacity bound | 17 | pending | — | — |
| 546 | C3-0405 | Collatz | Minimum predecessor function | Dominance envelope | 17 | pending | — | — |
| 547 | C3-0406 | Collatz | Minimum predecessor function | Backward affine recurrence | 17 | pending | — | — |
| 548 | C3-0408 | Collatz | Minimum predecessor function | Asynchronous coupling | 17 | pending | — | — |
| 549 | C3-0409 | Collatz | Minimum predecessor function | Costed integer lattice search | 17 | pending | — | — |
| 550 | C3-0410 | Collatz | Minimum predecessor function | Classical comparison | 17 | pending | — | — |
| 551 | C3-0501 | Collatz | 3-adic shadow obstruction | CRT inverse fibre | 17 | pending | — | — |
| 552 | C3-0502 | Collatz | 3-adic shadow obstruction | Odd-budget branch-and-bound | 17 | pending | — | — |
| 553 | C3-0503 | Collatz | 3-adic shadow obstruction | Shifted-coordinate factorization | 17 | pending | — | — |
| 554 | C3-0504 | Collatz | 3-adic shadow obstruction | 3-adic capacity bound | 17 | pending | — | — |
| 555 | C3-0505 | Collatz | 3-adic shadow obstruction | Dominance envelope | 17 | pending | — | — |
| 556 | C3-0506 | Collatz | 3-adic shadow obstruction | Backward affine recurrence | 17 | pending | — | — |
| 557 | C3-0508 | Collatz | 3-adic shadow obstruction | Asynchronous coupling | 17 | pending | — | — |
| 558 | C3-0509 | Collatz | 3-adic shadow obstruction | Costed integer lattice search | 17 | pending | — | — |
| 559 | C3-0510 | Collatz | 3-adic shadow obstruction | Classical comparison | 17 | pending | — | — |
| 560 | C3-0701 | Collatz | Offset envelope equivalence | CRT inverse fibre | 17 | pending | — | — |
| 561 | C3-0702 | Collatz | Offset envelope equivalence | Odd-budget branch-and-bound | 17 | pending | — | — |
| 562 | C3-0703 | Collatz | Offset envelope equivalence | Shifted-coordinate factorization | 17 | pending | — | — |
| 563 | C3-0704 | Collatz | Offset envelope equivalence | 3-adic capacity bound | 17 | pending | — | — |
| 564 | C3-0705 | Collatz | Offset envelope equivalence | Dominance envelope | 17 | pending | — | — |
| 565 | C3-0706 | Collatz | Offset envelope equivalence | Backward affine recurrence | 17 | pending | — | — |
| 566 | C3-0708 | Collatz | Offset envelope equivalence | Asynchronous coupling | 17 | pending | — | — |
| 567 | C3-0709 | Collatz | Offset envelope equivalence | Costed integer lattice search | 17 | pending | — | — |
| 568 | C3-0710 | Collatz | Offset envelope equivalence | Classical comparison | 17 | pending | — | — |
| 569 | C4-0103 | Collatz | One-halving equivalence fidelity | Compensation ledger | 17 | pending | — | — |
| 570 | C4-0207 | Collatz | Restart map admissibility | Minimal failure induction | 17 | pending | — | — |
| 571 | C4-0307 | Collatz | Compensated block inequality | Minimal failure induction | 17 | pending | — | — |
| 572 | C4-0407 | Collatz | Unbounded delayed contraction | Minimal failure induction | 17 | pending | — | — |
| 573 | C4-0503 | Collatz | 8/9 contraction siblings | Compensation ledger | 17 | pending | — | — |
| 574 | C4-0601 | Collatz | No-return family | Valuation stratification | 17 | pending | — | — |
| 575 | C4-0602 | Collatz | No-return family | CRT concatenation | 17 | pending | — | — |
| 576 | C4-0604 | Collatz | No-return family | Inverse detour | 17 | pending | — | — |
| 577 | C4-0605 | Collatz | No-return family | Block grammar | 17 | pending | — | — |
| 578 | C4-0606 | Collatz | No-return family | Symmetric reversal of arms | 17 | pending | — | — |
| 579 | C4-0608 | Collatz | No-return family | Shortest-trace lower bound | 17 | pending | — | — |
| 580 | C4-0609 | Collatz | No-return family | Family pump | 17 | pending | — | — |
| 581 | C4-0610 | Collatz | No-return family | Complement classifier | 17 | pending | — | — |
| 582 | C4-0707 | Collatz | One-halving changing reference | Minimal failure induction | 17 | pending | — | — |
| 583 | C4-0803 | Collatz | Exact-depth boundary | Compensation ledger | 17 | pending | — | — |
| 584 | C4-0903 | Collatz | Iterated bridge termination | Compensation ledger | 17 | pending | — | — |
| 585 | C4-1007 | Collatz | Exit-word complement | Minimal failure induction | 17 | pending | — | — |
| 586 | C5-0305 | Collatz | Multi-coordinate rank | Negative-cycle search | 17 | pending | — | — |
| 587 | C5-0307 | Collatz | Multi-coordinate rank | Minimal-counterexample coalescence | 17 | pending | — | — |
| 588 | C5-0308 | Collatz | Multi-coordinate rank | Summary separation | 17 | pending | — | — |
| 589 | C5-0401 | Collatz | Strong-induction base interface | Affine potential synthesis | 17 | pending | — | — |
| 590 | C5-0402 | Collatz | Strong-induction base interface | Lexicographic valuation rank | 17 | pending | — | — |
| 591 | C5-0404 | Collatz | Strong-induction base interface | Induction family choice | 17 | pending | — | — |
| 592 | C5-0406 | Collatz | Strong-induction base interface | Worst-case drift | 17 | pending | — | — |
| 593 | C5-0409 | Collatz | Strong-induction base interface | Boundary layer analysis | 17 | pending | — | — |
| 594 | C5-0410 | Collatz | Strong-induction base interface | Proof-rank versus numerical rank | 17 | pending | — | — |
| 595 | C5-0705 | Collatz | Certificate obstruction versus divergence | Negative-cycle search | 17 | pending | — | — |
| 596 | C5-0707 | Collatz | Certificate obstruction versus divergence | Minimal-counterexample coalescence | 17 | pending | — | — |
| 597 | C5-0708 | Collatz | Certificate obstruction versus divergence | Summary separation | 17 | pending | — | — |
| 598 | C5-1003 | Collatz | Global rank feasibility | Checkpoint compression | 17 | pending | — | — |
| 599 | C6-0301 | Collatz | Rank-paid losses by octave | Held-out octave fit | 17 | pending | — | — |
| 600 | C6-0303 | Collatz | Rank-paid losses by octave | Worst-block sampling | 17 | pending | — | — |
| 601 | C6-0305 | Collatz | Rank-paid losses by octave | Conflict dual | 17 | pending | — | — |
| 602 | C6-0306 | Collatz | Rank-paid losses by octave | Fingerprint encoding | 17 | prioritized — fingerprint target | — | — |
| 603 | C6-0307 | Collatz | Rank-paid losses by octave | Null model stress test | 17 | pending | — | — |
| 604 | C6-0308 | Collatz | Rank-paid losses by octave | Quantile rather than mean | 17 | pending | — | — |
| 605 | C6-0309 | Collatz | Rank-paid losses by octave | Adversarial matching | 17 | pending | — | — |
| 606 | C8-0801 | Collatz | Machine arithmetic audit | Lean theorem pin | 17 | pending | — | — |
| 607 | C8-0806 | Collatz | Machine arithmetic audit | Minimal proof replay | 17 | pending | — | — |
| 608 | C8-0809 | Collatz | Machine arithmetic audit | Compact witness escrow | 17 | pending | — | — |
| 609 | C8-0901 | Collatz | Deduplicate normalized traces | Lean theorem pin | 17 | pending | — | — |
| 610 | C8-0906 | Collatz | Deduplicate normalized traces | Minimal proof replay | 17 | pending | — | — |
| 611 | C8-0909 | Collatz | Deduplicate normalized traces | Compact witness escrow | 17 | pending | — | — |
| 612 | H-0101 | Hardy | Degree-12 survivor atlas | Fixed polynomial separation | 17 | pending | — | — |
| 613 | H-0201 | Hardy | Compact nonsaddle exclusion | Fixed polynomial separation | 17 | pending | — | — |
| 614 | H-0302 | Hardy | Gamma reference subtraction | Backward recurrence folding | 17 | pending | — | — |
| 615 | H-0303 | Hardy | Gamma reference subtraction | Higher-order outward Taylor | 17 | pending | — | — |
| 616 | H-0304 | Hardy | Gamma reference subtraction | Jacobi singular policy | 17 | pending | — | — |
| 617 | H-0306 | Hardy | Gamma reference subtraction | Directed saddle determinant | 17 | pending | — | — |
| 618 | H-0307 | Hardy | Gamma reference subtraction | Chebyshev width screen | 17 | pending | — | — |
| 619 | H-0308 | Hardy | Gamma reference subtraction | Regular compact atlas | 17 | pending | — | — |
| 620 | H-0309 | Hardy | Gamma reference subtraction | Boundary blow-up | 17 | pending | — | — |
| 621 | H-0310 | Hardy | Gamma reference subtraction | Objective dominance cutoff | 17 | pending | — | — |
| 622 | H-0402 | Hardy | Higher-order interval arithmetic | Backward recurrence folding | 17 | pending | — | — |
| 623 | H-0403 | Hardy | Higher-order interval arithmetic | Higher-order outward Taylor | 17 | pending | — | — |
| 624 | H-0404 | Hardy | Higher-order interval arithmetic | Jacobi singular policy | 17 | pending | — | — |
| 625 | H-0405 | Hardy | Higher-order interval arithmetic | Mandatory reference component | 17 | pending | — | — |
| 626 | H-0406 | Hardy | Higher-order interval arithmetic | Directed saddle determinant | 17 | pending | — | — |
| 627 | H-0407 | Hardy | Higher-order interval arithmetic | Chebyshev width screen | 17 | pending | — | — |
| 628 | H-0408 | Hardy | Higher-order interval arithmetic | Regular compact atlas | 17 | pending | — | — |
| 629 | H-0409 | Hardy | Higher-order interval arithmetic | Boundary blow-up | 17 | pending | — | — |
| 630 | H-0410 | Hardy | Higher-order interval arithmetic | Objective dominance cutoff | 17 | pending | — | — |
| 631 | H-0602 | Hardy | Suffix-memory obstruction | Backward recurrence folding | 17 | pending | — | — |
| 632 | H-0603 | Hardy | Suffix-memory obstruction | Higher-order outward Taylor | 17 | pending | — | — |
| 633 | H-0604 | Hardy | Suffix-memory obstruction | Jacobi singular policy | 17 | pending | — | — |
| 634 | H-0605 | Hardy | Suffix-memory obstruction | Mandatory reference component | 17 | pending | — | — |
| 635 | H-0606 | Hardy | Suffix-memory obstruction | Directed saddle determinant | 17 | pending | — | — |
| 636 | H-0607 | Hardy | Suffix-memory obstruction | Chebyshev width screen | 17 | pending | — | — |
| 637 | H-0608 | Hardy | Suffix-memory obstruction | Regular compact atlas | 17 | pending | — | — |
| 638 | H-0609 | Hardy | Suffix-memory obstruction | Boundary blow-up | 17 | pending | — | — |
| 639 | H-0610 | Hardy | Suffix-memory obstruction | Objective dominance cutoff | 17 | pending | — | — |
| 640 | H-0701 | Hardy | Boundary branch transfer | Fixed polynomial separation | 17 | pending | — | — |
| 641 | H-0801 | Hardy | Moment / objective bridge | Fixed polynomial separation | 17 | pending | — | — |
| 642 | H-1001 | Hardy | Two-atom versus one-atom summit | Fixed polynomial separation | 17 | pending | — | — |
| 643 | S-0405 | Sidon | Scalar reflection cap barrier | Endpoint-error transport | 17 | pending | — | — |
| 644 | S-0501 | Sidon | Lattice hole location | Reflected-window variance | 17 | pending | — | — |
| 645 | S-0502 | Sidon | Lattice hole location | Sum-slot gap dual | 17 | pending | — | — |
| 646 | S-0503 | Sidon | Lattice hole location | Three-mark incidence | 17 | pending | — | — |
| 647 | S-0504 | Sidon | Lattice hole location | Multiscale window overlap | 17 | pending | — | — |
| 648 | S-0506 | Sidon | Lattice hole location | Extremal configuration falsification | 17 | pending | — | — |
| 649 | S-0507 | Sidon | Lattice hole location | Robust planted blocks | 17 | pending | — | — |
| 650 | S-0508 | Sidon | Lattice hole location | Second-moment capacity | 17 | pending | — | — |
| 651 | S-0509 | Sidon | Lattice hole location | Same-modulus replacement | 17 | pending | — | — |
| 652 | S-0510 | Sidon | Lattice hole location | Directed optimization witness | 17 | pending | — | — |
| 653 | S-0701 | Sidon | Simultaneous lag budget | Reflected-window variance | 17 | pending | — | — |
| 654 | S-0702 | Sidon | Simultaneous lag budget | Sum-slot gap dual | 17 | pending | — | — |
| 655 | S-0703 | Sidon | Simultaneous lag budget | Three-mark incidence | 17 | pending | — | — |
| 656 | S-0704 | Sidon | Simultaneous lag budget | Multiscale window overlap | 17 | pending | — | — |
| 657 | S-0706 | Sidon | Simultaneous lag budget | Extremal configuration falsification | 17 | pending | — | — |
| 658 | S-0707 | Sidon | Simultaneous lag budget | Robust planted blocks | 17 | pending | — | — |
| 659 | S-0708 | Sidon | Simultaneous lag budget | Second-moment capacity | 17 | pending | — | — |
| 660 | S-0709 | Sidon | Simultaneous lag budget | Same-modulus replacement | 17 | pending | — | — |
| 661 | S-0710 | Sidon | Simultaneous lag budget | Directed optimization witness | 17 | pending | — | — |
| 662 | C3-0407 | Collatz | Minimum predecessor function | Universal cylinder obstruction | 16 | pending | — | — |
| 663 | C3-0507 | Collatz | 3-adic shadow obstruction | Universal cylinder obstruction | 16 | pending | — | — |
| 664 | C3-0601 | Collatz | Inverse parity compression | CRT inverse fibre | 16 | pending | — | — |
| 665 | C3-0602 | Collatz | Inverse parity compression | Odd-budget branch-and-bound | 16 | pending | — | — |
| 666 | C3-0603 | Collatz | Inverse parity compression | Shifted-coordinate factorization | 16 | pending | — | — |
| 667 | C3-0604 | Collatz | Inverse parity compression | 3-adic capacity bound | 16 | pending | — | — |
| 668 | C3-0605 | Collatz | Inverse parity compression | Dominance envelope | 16 | pending | — | — |
| 669 | C3-0606 | Collatz | Inverse parity compression | Backward affine recurrence | 16 | pending | — | — |
| 670 | C3-0608 | Collatz | Inverse parity compression | Asynchronous coupling | 16 | pending | — | — |
| 671 | C3-0609 | Collatz | Inverse parity compression | Costed integer lattice search | 16 | pending | — | — |
| 672 | C3-0610 | Collatz | Inverse parity compression | Classical comparison | 16 | pending | — | — |
| 673 | C3-0707 | Collatz | Offset envelope equivalence | Universal cylinder obstruction | 16 | pending | — | — |
| 674 | C3-0801 | Collatz | Entrance into divisible-by-three states | CRT inverse fibre | 16 | pending | — | — |
| 675 | C3-0802 | Collatz | Entrance into divisible-by-three states | Odd-budget branch-and-bound | 16 | pending | — | — |
| 676 | C3-0803 | Collatz | Entrance into divisible-by-three states | Shifted-coordinate factorization | 16 | pending | — | — |
| 677 | C3-0804 | Collatz | Entrance into divisible-by-three states | 3-adic capacity bound | 16 | pending | — | — |
| 678 | C3-0805 | Collatz | Entrance into divisible-by-three states | Dominance envelope | 16 | pending | — | — |
| 679 | C3-0806 | Collatz | Entrance into divisible-by-three states | Backward affine recurrence | 16 | pending | — | — |
| 680 | C3-0808 | Collatz | Entrance into divisible-by-three states | Asynchronous coupling | 16 | pending | — | — |
| 681 | C3-0809 | Collatz | Entrance into divisible-by-three states | Costed integer lattice search | 16 | pending | — | — |
| 682 | C3-0810 | Collatz | Entrance into divisible-by-three states | Classical comparison | 16 | pending | — | — |
| 683 | C3-0901 | Collatz | Lifting residue transport | CRT inverse fibre | 16 | pending | — | — |
| 684 | C3-0902 | Collatz | Lifting residue transport | Odd-budget branch-and-bound | 16 | pending | — | — |
| 685 | C3-0903 | Collatz | Lifting residue transport | Shifted-coordinate factorization | 16 | pending | — | — |
| 686 | C3-0904 | Collatz | Lifting residue transport | 3-adic capacity bound | 16 | pending | — | — |
| 687 | C3-0905 | Collatz | Lifting residue transport | Dominance envelope | 16 | pending | — | — |
| 688 | C3-0906 | Collatz | Lifting residue transport | Backward affine recurrence | 16 | pending | — | — |
| 689 | C3-0908 | Collatz | Lifting residue transport | Asynchronous coupling | 16 | pending | — | — |
| 690 | C3-0909 | Collatz | Lifting residue transport | Costed integer lattice search | 16 | pending | — | — |
| 691 | C3-0910 | Collatz | Lifting residue transport | Classical comparison | 16 | pending | — | — |
| 692 | C3-1001 | Collatz | Prior-art boundary | CRT inverse fibre | 16 | pending | — | — |
| 693 | C3-1002 | Collatz | Prior-art boundary | Odd-budget branch-and-bound | 16 | pending | — | — |
| 694 | C3-1003 | Collatz | Prior-art boundary | Shifted-coordinate factorization | 16 | pending | — | — |
| 695 | C3-1004 | Collatz | Prior-art boundary | 3-adic capacity bound | 16 | pending | — | — |
| 696 | C3-1005 | Collatz | Prior-art boundary | Dominance envelope | 16 | pending | — | — |
| 697 | C3-1006 | Collatz | Prior-art boundary | Backward affine recurrence | 16 | pending | — | — |
| 698 | C3-1008 | Collatz | Prior-art boundary | Asynchronous coupling | 16 | pending | — | — |
| 699 | C3-1009 | Collatz | Prior-art boundary | Costed integer lattice search | 16 | pending | — | — |
| 700 | C3-1010 | Collatz | Prior-art boundary | Classical comparison | 16 | pending | — | — |
| 701 | C4-0203 | Collatz | Restart map admissibility | Compensation ledger | 16 | pending | — | — |
| 702 | C4-0303 | Collatz | Compensated block inequality | Compensation ledger | 16 | pending | — | — |
| 703 | C4-0403 | Collatz | Unbounded delayed contraction | Compensation ledger | 16 | pending | — | — |
| 704 | C4-0607 | Collatz | No-return family | Minimal failure induction | 16 | pending | — | — |
| 705 | C4-0703 | Collatz | One-halving changing reference | Compensation ledger | 16 | pending | — | — |
| 706 | C4-1003 | Collatz | Exit-word complement | Compensation ledger | 16 | pending | — | — |
| 707 | C5-0101 | Collatz | Whole-prefix obstruction | Affine potential synthesis | 16 | pending | — | — |
| 708 | C5-0102 | Collatz | Whole-prefix obstruction | Lexicographic valuation rank | 16 | pending | — | — |
| 709 | C5-0104 | Collatz | Whole-prefix obstruction | Induction family choice | 16 | pending | — | — |
| 710 | C5-0106 | Collatz | Whole-prefix obstruction | Worst-case drift | 16 | pending | — | — |
| 711 | C5-0109 | Collatz | Whole-prefix obstruction | Boundary layer analysis | 16 | pending | — | — |
| 712 | C5-0110 | Collatz | Whole-prefix obstruction | Proof-rank versus numerical rank | 16 | pending | — | — |
| 713 | C5-0201 | Collatz | Smaller-companion return | Affine potential synthesis | 16 | pending | — | — |
| 714 | C5-0202 | Collatz | Smaller-companion return | Lexicographic valuation rank | 16 | pending | — | — |
| 715 | C5-0204 | Collatz | Smaller-companion return | Induction family choice | 16 | pending | — | — |
| 716 | C5-0206 | Collatz | Smaller-companion return | Worst-case drift | 16 | pending | — | — |
| 717 | C5-0209 | Collatz | Smaller-companion return | Boundary layer analysis | 16 | pending | — | — |
| 718 | C5-0210 | Collatz | Smaller-companion return | Proof-rank versus numerical rank | 16 | pending | — | — |
| 719 | C5-0303 | Collatz | Multi-coordinate rank | Checkpoint compression | 16 | pending | — | — |
| 720 | C5-0405 | Collatz | Strong-induction base interface | Negative-cycle search | 16 | pending | — | — |
| 721 | C5-0407 | Collatz | Strong-induction base interface | Minimal-counterexample coalescence | 16 | pending | — | — |
| 722 | C5-0408 | Collatz | Strong-induction base interface | Summary separation | 16 | pending | — | — |
| 723 | C5-0601 | Collatz | Nonstrict moves and strict checkpoints | Affine potential synthesis | 16 | pending | — | — |
| 724 | C5-0602 | Collatz | Nonstrict moves and strict checkpoints | Lexicographic valuation rank | 16 | pending | — | — |
| 725 | C5-0604 | Collatz | Nonstrict moves and strict checkpoints | Induction family choice | 16 | pending | — | — |
| 726 | C5-0606 | Collatz | Nonstrict moves and strict checkpoints | Worst-case drift | 16 | pending | — | — |
| 727 | C5-0609 | Collatz | Nonstrict moves and strict checkpoints | Boundary layer analysis | 16 | pending | — | — |
| 728 | C5-0610 | Collatz | Nonstrict moves and strict checkpoints | Proof-rank versus numerical rank | 16 | pending | — | — |
| 729 | C5-0703 | Collatz | Certificate obstruction versus divergence | Checkpoint compression | 16 | pending | — | — |
| 730 | C5-0801 | Collatz | Structural predecessor competition | Affine potential synthesis | 16 | pending | — | — |
| 731 | C5-0802 | Collatz | Structural predecessor competition | Lexicographic valuation rank | 16 | pending | — | — |
| 732 | C5-0804 | Collatz | Structural predecessor competition | Induction family choice | 16 | pending | — | — |
| 733 | C5-0806 | Collatz | Structural predecessor competition | Worst-case drift | 16 | pending | — | — |
| 734 | C5-0809 | Collatz | Structural predecessor competition | Boundary layer analysis | 16 | pending | — | — |
| 735 | C5-0810 | Collatz | Structural predecessor competition | Proof-rank versus numerical rank | 16 | pending | — | — |
| 736 | C5-0901 | Collatz | Cutoff-stable valuation partitions | Affine potential synthesis | 16 | pending | — | — |
| 737 | C5-0902 | Collatz | Cutoff-stable valuation partitions | Lexicographic valuation rank | 16 | pending | — | — |
| 738 | C5-0904 | Collatz | Cutoff-stable valuation partitions | Induction family choice | 16 | pending | — | — |
| 739 | C5-0906 | Collatz | Cutoff-stable valuation partitions | Worst-case drift | 16 | pending | — | — |
| 740 | C5-0909 | Collatz | Cutoff-stable valuation partitions | Boundary layer analysis | 16 | pending | — | — |
| 741 | C5-0910 | Collatz | Cutoff-stable valuation partitions | Proof-rank versus numerical rank | 16 | pending | — | — |
| 742 | C6-0103 | Collatz | Octave exponent audit | Worst-block sampling | 16 | pending | — | — |
| 743 | C6-0105 | Collatz | Octave exponent audit | Conflict dual | 16 | pending | — | — |
| 744 | C6-0106 | Collatz | Octave exponent audit | Fingerprint encoding | 16 | prioritized — fingerprint target | — | — |
| 745 | C6-0107 | Collatz | Octave exponent audit | Null model stress test | 16 | pending | — | — |
| 746 | C6-0108 | Collatz | Octave exponent audit | Quantile rather than mean | 16 | pending | — | — |
| 747 | C6-0109 | Collatz | Octave exponent audit | Adversarial matching | 16 | pending | — | — |
| 748 | C6-1001 | Collatz | Deterministic coverage accounting | Held-out octave fit | 16 | pending | — | — |
| 749 | C6-1003 | Collatz | Deterministic coverage accounting | Worst-block sampling | 16 | pending | — | — |
| 750 | C6-1005 | Collatz | Deterministic coverage accounting | Conflict dual | 16 | pending | — | — |
| 751 | C6-1006 | Collatz | Deterministic coverage accounting | Fingerprint encoding | 16 | prioritized — fingerprint target | — | — |
| 752 | C6-1007 | Collatz | Deterministic coverage accounting | Null model stress test | 16 | pending | — | — |
| 753 | C6-1008 | Collatz | Deterministic coverage accounting | Quantile rather than mean | 16 | pending | — | — |
| 754 | C6-1009 | Collatz | Deterministic coverage accounting | Adversarial matching | 16 | pending | — | — |
| 755 | C8-1001 | Collatz | Sound stopping condition | Lean theorem pin | 16 | pending | — | — |
| 756 | C8-1006 | Collatz | Sound stopping condition | Minimal proof replay | 16 | pending | — | — |
| 757 | C8-1009 | Collatz | Sound stopping condition | Compact witness escrow | 16 | pending | — | — |
| 758 | H-0301 | Hardy | Gamma reference subtraction | Fixed polynomial separation | 16 | pending | — | — |
| 759 | H-0401 | Hardy | Higher-order interval arithmetic | Fixed polynomial separation | 16 | pending | — | — |
| 760 | H-0601 | Hardy | Suffix-memory obstruction | Fixed polynomial separation | 16 | pending | — | — |
| 761 | S-0205 | Sidon | Minimum-width saturation inverse | Endpoint-error transport | 16 | pending | — | — |
| 762 | S-0601 | Sidon | Low-entropy coherent offsets | Reflected-window variance | 16 | pending | — | — |
| 763 | S-0602 | Sidon | Low-entropy coherent offsets | Sum-slot gap dual | 16 | pending | — | — |
| 764 | S-0603 | Sidon | Low-entropy coherent offsets | Three-mark incidence | 16 | pending | — | — |
| 765 | S-0604 | Sidon | Low-entropy coherent offsets | Multiscale window overlap | 16 | pending | — | — |
| 766 | S-0606 | Sidon | Low-entropy coherent offsets | Extremal configuration falsification | 16 | pending | — | — |
| 767 | S-0607 | Sidon | Low-entropy coherent offsets | Robust planted blocks | 16 | pending | — | — |
| 768 | S-0608 | Sidon | Low-entropy coherent offsets | Second-moment capacity | 16 | pending | — | — |
| 769 | S-0609 | Sidon | Low-entropy coherent offsets | Same-modulus replacement | 16 | pending | — | — |
| 770 | S-0610 | Sidon | Low-entropy coherent offsets | Directed optimization witness | 16 | pending | — | — |
| 771 | S-0801 | Sidon | Singer insertion follow-through | Reflected-window variance | 16 | pending | — | — |
| 772 | S-0802 | Sidon | Singer insertion follow-through | Sum-slot gap dual | 16 | pending | — | — |
| 773 | S-0803 | Sidon | Singer insertion follow-through | Three-mark incidence | 16 | pending | — | — |
| 774 | S-0804 | Sidon | Singer insertion follow-through | Multiscale window overlap | 16 | pending | — | — |
| 775 | S-0806 | Sidon | Singer insertion follow-through | Extremal configuration falsification | 16 | pending | — | — |
| 776 | S-0807 | Sidon | Singer insertion follow-through | Robust planted blocks | 16 | pending | — | — |
| 777 | S-0808 | Sidon | Singer insertion follow-through | Second-moment capacity | 16 | pending | — | — |
| 778 | S-0809 | Sidon | Singer insertion follow-through | Same-modulus replacement | 16 | pending | — | — |
| 779 | S-0810 | Sidon | Singer insertion follow-through | Directed optimization witness | 16 | pending | — | — |
| 780 | S-0905 | Sidon | Three-mark transport | Endpoint-error transport | 16 | pending | — | — |
| 781 | S-1005 | Sidon | Bound amplification | Endpoint-error transport | 16 | pending | — | — |
| 782 | C3-0607 | Collatz | Inverse parity compression | Universal cylinder obstruction | 15 | pending | — | — |
| 783 | C3-0807 | Collatz | Entrance into divisible-by-three states | Universal cylinder obstruction | 15 | pending | — | — |
| 784 | C3-0907 | Collatz | Lifting residue transport | Universal cylinder obstruction | 15 | pending | — | — |
| 785 | C3-1007 | Collatz | Prior-art boundary | Universal cylinder obstruction | 15 | pending | — | — |
| 786 | C4-0603 | Collatz | No-return family | Compensation ledger | 15 | pending | — | — |
| 787 | C5-0105 | Collatz | Whole-prefix obstruction | Negative-cycle search | 15 | pending | — | — |
| 788 | C5-0107 | Collatz | Whole-prefix obstruction | Minimal-counterexample coalescence | 15 | pending | — | — |
| 789 | C5-0108 | Collatz | Whole-prefix obstruction | Summary separation | 15 | pending | — | — |
| 790 | C5-0205 | Collatz | Smaller-companion return | Negative-cycle search | 15 | pending | — | — |
| 791 | C5-0207 | Collatz | Smaller-companion return | Minimal-counterexample coalescence | 15 | pending | — | — |
| 792 | C5-0208 | Collatz | Smaller-companion return | Summary separation | 15 | pending | — | — |
| 793 | C5-0403 | Collatz | Strong-induction base interface | Checkpoint compression | 15 | pending | — | — |
| 794 | C5-0501 | Collatz | First climb cumulative growth | Affine potential synthesis | 15 | pending | — | — |
| 795 | C5-0502 | Collatz | First climb cumulative growth | Lexicographic valuation rank | 15 | pending | — | — |
| 796 | C5-0504 | Collatz | First climb cumulative growth | Induction family choice | 15 | pending | — | — |
| 797 | C5-0506 | Collatz | First climb cumulative growth | Worst-case drift | 15 | pending | — | — |
| 798 | C5-0509 | Collatz | First climb cumulative growth | Boundary layer analysis | 15 | pending | — | — |
| 799 | C5-0510 | Collatz | First climb cumulative growth | Proof-rank versus numerical rank | 15 | pending | — | — |
| 800 | C5-0605 | Collatz | Nonstrict moves and strict checkpoints | Negative-cycle search | 15 | pending | — | — |
| 801 | C5-0607 | Collatz | Nonstrict moves and strict checkpoints | Minimal-counterexample coalescence | 15 | pending | — | — |
| 802 | C5-0608 | Collatz | Nonstrict moves and strict checkpoints | Summary separation | 15 | pending | — | — |
| 803 | C5-0805 | Collatz | Structural predecessor competition | Negative-cycle search | 15 | pending | — | — |
| 804 | C5-0807 | Collatz | Structural predecessor competition | Minimal-counterexample coalescence | 15 | pending | — | — |
| 805 | C5-0808 | Collatz | Structural predecessor competition | Summary separation | 15 | pending | — | — |
| 806 | C5-0905 | Collatz | Cutoff-stable valuation partitions | Negative-cycle search | 15 | pending | — | — |
| 807 | C5-0907 | Collatz | Cutoff-stable valuation partitions | Minimal-counterexample coalescence | 15 | pending | — | — |
| 808 | C5-0908 | Collatz | Cutoff-stable valuation partitions | Summary separation | 15 | pending | — | — |
| 809 | C6-0201 | Collatz | Density-to-block transfer | Held-out octave fit | 15 | pending | — | — |
| 810 | C6-0203 | Collatz | Density-to-block transfer | Worst-block sampling | 15 | pending | — | — |
| 811 | C6-0205 | Collatz | Density-to-block transfer | Conflict dual | 15 | pending | — | — |
| 812 | C6-0206 | Collatz | Density-to-block transfer | Fingerprint encoding | 15 | prioritized — fingerprint target | — | — |
| 813 | C6-0207 | Collatz | Density-to-block transfer | Null model stress test | 15 | pending | — | — |
| 814 | C6-0208 | Collatz | Density-to-block transfer | Quantile rather than mean | 15 | pending | — | — |
| 815 | C6-0209 | Collatz | Density-to-block transfer | Adversarial matching | 15 | pending | — | — |
| 816 | C6-0302 | Collatz | Rank-paid losses by octave | Exact inclusion census | 15 | pending | — | — |
| 817 | C6-0304 | Collatz | Rank-paid losses by octave | Deletion ledger | 15 | pending | — | — |
| 818 | C6-0310 | Collatz | Rank-paid losses by octave | Set-union replay | 15 | pending | — | — |
| 819 | C6-0601 | Collatz | Adversarial control rows | Held-out octave fit | 15 | pending | — | — |
| 820 | C6-0603 | Collatz | Adversarial control rows | Worst-block sampling | 15 | pending | — | — |
| 821 | C6-0605 | Collatz | Adversarial control rows | Conflict dual | 15 | pending | — | — |
| 822 | C6-0606 | Collatz | Adversarial control rows | Fingerprint encoding | 15 | prioritized — fingerprint target | — | — |
| 823 | C6-0607 | Collatz | Adversarial control rows | Null model stress test | 15 | pending | — | — |
| 824 | C6-0608 | Collatz | Adversarial control rows | Quantile rather than mean | 15 | pending | — | — |
| 825 | C6-0609 | Collatz | Adversarial control rows | Adversarial matching | 15 | pending | — | — |
| 826 | S-0505 | Sidon | Lattice hole location | Endpoint-error transport | 15 | pending | — | — |
| 827 | S-0705 | Sidon | Simultaneous lag budget | Endpoint-error transport | 15 | pending | — | — |
| 828 | C5-0103 | Collatz | Whole-prefix obstruction | Checkpoint compression | 14 | pending | — | — |
| 829 | C5-0203 | Collatz | Smaller-companion return | Checkpoint compression | 14 | pending | — | — |
| 830 | C5-0505 | Collatz | First climb cumulative growth | Negative-cycle search | 14 | pending | — | — |
| 831 | C5-0507 | Collatz | First climb cumulative growth | Minimal-counterexample coalescence | 14 | pending | — | — |
| 832 | C5-0508 | Collatz | First climb cumulative growth | Summary separation | 14 | pending | — | — |
| 833 | C5-0603 | Collatz | Nonstrict moves and strict checkpoints | Checkpoint compression | 14 | pending | — | — |
| 834 | C5-0803 | Collatz | Structural predecessor competition | Checkpoint compression | 14 | pending | — | — |
| 835 | C5-0903 | Collatz | Cutoff-stable valuation partitions | Checkpoint compression | 14 | pending | — | — |
| 836 | C6-0102 | Collatz | Octave exponent audit | Exact inclusion census | 14 | pending | — | — |
| 837 | C6-0104 | Collatz | Octave exponent audit | Deletion ledger | 14 | pending | — | — |
| 838 | C6-0110 | Collatz | Octave exponent audit | Set-union replay | 14 | pending | — | — |
| 839 | C6-0401 | Collatz | Conflict hypergraph degree | Held-out octave fit | 14 | pending | — | — |
| 840 | C6-0403 | Collatz | Conflict hypergraph degree | Worst-block sampling | 14 | pending | — | — |
| 841 | C6-0405 | Collatz | Conflict hypergraph degree | Conflict dual | 14 | pending | — | — |
| 842 | C6-0406 | Collatz | Conflict hypergraph degree | Fingerprint encoding | 14 | prioritized — fingerprint target | — | — |
| 843 | C6-0407 | Collatz | Conflict hypergraph degree | Null model stress test | 14 | pending | — | — |
| 844 | C6-0408 | Collatz | Conflict hypergraph degree | Quantile rather than mean | 14 | pending | — | — |
| 845 | C6-0409 | Collatz | Conflict hypergraph degree | Adversarial matching | 14 | pending | — | — |
| 846 | C6-0501 | Collatz | Container fingerprint | Held-out octave fit | 14 | FAIL | FAIL — 1/4 held-out octaves pass; density falls every octave from 2^25 | C6-0501-0510/C6-0501-0510-REPORT.md |
| 847 | C6-0503 | Collatz | Container fingerprint | Worst-block sampling | 14 | FAIL | FAIL — worst prog 1+64t 11/17 vs best 24+32t 37/39; worst octave 2^31 density 6/466033 | C6-0501-0510/C6-0501-0510-REPORT.md |
| 848 | C6-0505 | Collatz | Container fingerprint | Conflict dual | 14 | FAIL | FAIL — degree/codegree certificates; no usable container bound | C6-0501-0510/C6-0501-0510-REPORT.md |
| 849 | C6-0506 | Collatz | Container fingerprint | Fingerprint encoding | 14 | FAIL | FAIL — greedy fingerprint best bound equals trivial count in every case | C6-0501-0510/C6-0501-0510-REPORT.md |
| 850 | C6-0507 | Collatz | Container fingerprint | Null model stress test | 14 | FAIL | FAIL — null reproduces the data; missing transfer hypothesis named | C6-0501-0510/C6-0501-0510-REPORT.md |
| 851 | C6-0508 | Collatz | Container fingerprint | Quantile rather than mean | 14 | FAIL | FAIL — steps-to-1 median 100 (survivors) / 104 (paid); no monotone change-point | C6-0501-0510/C6-0501-0510-REPORT.md |
| 852 | C6-0509 | Collatz | Container fingerprint | Adversarial matching | 14 | FAIL | FAIL — 47 matched pairs, 0 unmatched; 2 full-feature collisions with opposite outcomes | C6-0501-0510/C6-0501-0510-REPORT.md |
| 853 | C6-0701 | Collatz | Conditional model calibration | Held-out octave fit | 14 | pending | — | — |
| 854 | C6-0703 | Collatz | Conditional model calibration | Worst-block sampling | 14 | pending | — | — |
| 855 | C6-0705 | Collatz | Conditional model calibration | Conflict dual | 14 | pending | — | — |
| 856 | C6-0706 | Collatz | Conditional model calibration | Fingerprint encoding | 14 | prioritized — fingerprint target | — | — |
| 857 | C6-0707 | Collatz | Conditional model calibration | Null model stress test | 14 | pending | — | — |
| 858 | C6-0708 | Collatz | Conditional model calibration | Quantile rather than mean | 14 | pending | — | — |
| 859 | C6-0709 | Collatz | Conditional model calibration | Adversarial matching | 14 | pending | — | — |
| 860 | C6-0801 | Collatz | Compressed atlas suffix | Held-out octave fit | 14 | pending | — | — |
| 861 | C6-0803 | Collatz | Compressed atlas suffix | Worst-block sampling | 14 | pending | — | — |
| 862 | C6-0805 | Collatz | Compressed atlas suffix | Conflict dual | 14 | pending | — | — |
| 863 | C6-0806 | Collatz | Compressed atlas suffix | Fingerprint encoding | 14 | prioritized — fingerprint target | — | — |
| 864 | C6-0807 | Collatz | Compressed atlas suffix | Null model stress test | 14 | pending | — | — |
| 865 | C6-0808 | Collatz | Compressed atlas suffix | Quantile rather than mean | 14 | pending | — | — |
| 866 | C6-0809 | Collatz | Compressed atlas suffix | Adversarial matching | 14 | pending | — | — |
| 867 | C6-0901 | Collatz | Outlier-clock tail | Held-out octave fit | 14 | pending | — | — |
| 868 | C6-0903 | Collatz | Outlier-clock tail | Worst-block sampling | 14 | pending | — | — |
| 869 | C6-0905 | Collatz | Outlier-clock tail | Conflict dual | 14 | pending | — | — |
| 870 | C6-0906 | Collatz | Outlier-clock tail | Fingerprint encoding | 14 | prioritized — fingerprint target | — | — |
| 871 | C6-0907 | Collatz | Outlier-clock tail | Null model stress test | 14 | pending | — | — |
| 872 | C6-0908 | Collatz | Outlier-clock tail | Quantile rather than mean | 14 | pending | — | — |
| 873 | C6-0909 | Collatz | Outlier-clock tail | Adversarial matching | 14 | pending | — | — |
| 874 | C6-1002 | Collatz | Deterministic coverage accounting | Exact inclusion census | 14 | pending | — | — |
| 875 | C6-1004 | Collatz | Deterministic coverage accounting | Deletion ledger | 14 | pending | — | — |
| 876 | C6-1010 | Collatz | Deterministic coverage accounting | Set-union replay | 14 | pending | — | — |
| 877 | C7-0101 | Collatz | Affine graph fibre product | Fibre product | 14 | pending | — | — |
| 878 | C7-0102 | Collatz | Affine graph fibre product | Profinite inverse limit | 14 | pending | — | — |
| 879 | C7-0103 | Collatz | Affine graph fibre product | Normal-form elimination | 14 | pending | — | — |
| 880 | C7-0104 | Collatz | Affine graph fibre product | Affine-semigroup factorization | 14 | pending | — | — |
| 881 | C7-0107 | Collatz | Affine graph fibre product | Reparameterized coordinates | 14 | pending | — | — |
| 882 | C7-0108 | Collatz | Affine graph fibre product | Controlled gluing | 14 | pending | — | — |
| 883 | C7-0110 | Collatz | Affine graph fibre product | Compression lower bound | 14 | pending | — | — |
| 884 | C7-1001 | Collatz | Proof-complexity separation | Fibre product | 14 | pending | — | — |
| 885 | C7-1002 | Collatz | Proof-complexity separation | Profinite inverse limit | 14 | pending | — | — |
| 886 | C7-1003 | Collatz | Proof-complexity separation | Normal-form elimination | 14 | pending | — | — |
| 887 | C7-1004 | Collatz | Proof-complexity separation | Affine-semigroup factorization | 14 | pending | — | — |
| 888 | C7-1007 | Collatz | Proof-complexity separation | Reparameterized coordinates | 14 | pending | — | — |
| 889 | C7-1008 | Collatz | Proof-complexity separation | Controlled gluing | 14 | pending | — | — |
| 890 | C7-1010 | Collatz | Proof-complexity separation | Compression lower bound | 14 | pending | — | — |
| 891 | S-0605 | Sidon | Low-entropy coherent offsets | Endpoint-error transport | 14 | pending | — | — |
| 892 | S-0805 | Sidon | Singer insertion follow-through | Endpoint-error transport | 14 | pending | — | — |
| 893 | C5-0503 | Collatz | First climb cumulative growth | Checkpoint compression | 13 | pending | — | — |
| 894 | C6-0202 | Collatz | Density-to-block transfer | Exact inclusion census | 13 | pending | — | — |
| 895 | C6-0204 | Collatz | Density-to-block transfer | Deletion ledger | 13 | pending | — | — |
| 896 | C6-0210 | Collatz | Density-to-block transfer | Set-union replay | 13 | pending | — | — |
| 897 | C6-0602 | Collatz | Adversarial control rows | Exact inclusion census | 13 | pending | — | — |
| 898 | C6-0604 | Collatz | Adversarial control rows | Deletion ledger | 13 | pending | — | — |
| 899 | C6-0610 | Collatz | Adversarial control rows | Set-union replay | 13 | pending | — | — |
| 900 | C7-0106 | Collatz | Affine graph fibre product | Limiting countermodel | 13 | pending | — | — |
| 901 | C7-0201 | Collatz | Profinite closure gap | Fibre product | 13 | pending | — | — |
| 902 | C7-0202 | Collatz | Profinite closure gap | Profinite inverse limit | 13 | pending | — | — |
| 903 | C7-0203 | Collatz | Profinite closure gap | Normal-form elimination | 13 | pending | — | — |
| 904 | C7-0204 | Collatz | Profinite closure gap | Affine-semigroup factorization | 13 | pending | — | — |
| 905 | C7-0207 | Collatz | Profinite closure gap | Reparameterized coordinates | 13 | pending | — | — |
| 906 | C7-0208 | Collatz | Profinite closure gap | Controlled gluing | 13 | pending | — | — |
| 907 | C7-0210 | Collatz | Profinite closure gap | Compression lower bound | 13 | pending | — | — |
| 908 | C7-0301 | Collatz | Directed chart monoid | Fibre product | 13 | pending | — | — |
| 909 | C7-0302 | Collatz | Directed chart monoid | Profinite inverse limit | 13 | pending | — | — |
| 910 | C7-0303 | Collatz | Directed chart monoid | Normal-form elimination | 13 | pending | — | — |
| 911 | C7-0304 | Collatz | Directed chart monoid | Affine-semigroup factorization | 13 | pending | — | — |
| 912 | C7-0307 | Collatz | Directed chart monoid | Reparameterized coordinates | 13 | pending | — | — |
| 913 | C7-0308 | Collatz | Directed chart monoid | Controlled gluing | 13 | pending | — | — |
| 914 | C7-0310 | Collatz | Directed chart monoid | Compression lower bound | 13 | pending | — | — |
| 915 | C7-0401 | Collatz | Scale covariance | Fibre product | 13 | pending | — | — |
| 916 | C7-0402 | Collatz | Scale covariance | Profinite inverse limit | 13 | pending | — | — |
| 917 | C7-0403 | Collatz | Scale covariance | Normal-form elimination | 13 | pending | — | — |
| 918 | C7-0404 | Collatz | Scale covariance | Affine-semigroup factorization | 13 | pending | — | — |
| 919 | C7-0407 | Collatz | Scale covariance | Reparameterized coordinates | 13 | pending | — | — |
| 920 | C7-0408 | Collatz | Scale covariance | Controlled gluing | 13 | pending | — | — |
| 921 | C7-0410 | Collatz | Scale covariance | Compression lower bound | 13 | pending | — | — |
| 922 | C7-0501 | Collatz | Endpoint reparameterization | Fibre product | 13 | pending | — | — |
| 923 | C7-0502 | Collatz | Endpoint reparameterization | Profinite inverse limit | 13 | pending | — | — |
| 924 | C7-0503 | Collatz | Endpoint reparameterization | Normal-form elimination | 13 | pending | — | — |
| 925 | C7-0504 | Collatz | Endpoint reparameterization | Affine-semigroup factorization | 13 | pending | — | — |
| 926 | C7-0507 | Collatz | Endpoint reparameterization | Reparameterized coordinates | 13 | pending | — | — |
| 927 | C7-0508 | Collatz | Endpoint reparameterization | Controlled gluing | 13 | pending | — | — |
| 928 | C7-0510 | Collatz | Endpoint reparameterization | Compression lower bound | 13 | pending | — | — |
| 929 | C7-0701 | Collatz | Parity-word pumping | Fibre product | 13 | pending | — | — |
| 930 | C7-0702 | Collatz | Parity-word pumping | Profinite inverse limit | 13 | pending | — | — |
| 931 | C7-0703 | Collatz | Parity-word pumping | Normal-form elimination | 13 | pending | — | — |
| 932 | C7-0704 | Collatz | Parity-word pumping | Affine-semigroup factorization | 13 | pending | — | — |
| 933 | C7-0707 | Collatz | Parity-word pumping | Reparameterized coordinates | 13 | pending | — | — |
| 934 | C7-0708 | Collatz | Parity-word pumping | Controlled gluing | 13 | pending | — | — |
| 935 | C7-0710 | Collatz | Parity-word pumping | Compression lower bound | 13 | pending | — | — |
| 936 | C7-1006 | Collatz | Proof-complexity separation | Limiting countermodel | 13 | pending | — | — |
| 937 | C6-0402 | Collatz | Conflict hypergraph degree | Exact inclusion census | 12 | pending | — | — |
| 938 | C6-0404 | Collatz | Conflict hypergraph degree | Deletion ledger | 12 | pending | — | — |
| 939 | C6-0410 | Collatz | Conflict hypergraph degree | Set-union replay | 12 | pending | — | — |
| 940 | C6-0502 | Collatz | Container fingerprint | Exact inclusion census | 12 | FAIL | FAIL — 4 recounts agree: 269 = 222 + 47 | C6-0501-0510/C6-0501-0510-REPORT.md |
| 941 | C6-0504 | Collatz | Container fingerprint | Deletion ledger | 12 | FAIL | FAIL — 47/47 paid charged exactly once, by prog and by octave | C6-0501-0510/C6-0501-0510-REPORT.md |
| 942 | C6-0510 | Collatz | Container fingerprint | Set-union replay | 12 | FAIL | FAIL — 6 counts all 269; aliasing 0 (12 prog classes CRT-disjoint) | C6-0501-0510/C6-0501-0510-REPORT.md |
| 943 | C6-0702 | Collatz | Conditional model calibration | Exact inclusion census | 12 | pending | — | — |
| 944 | C6-0704 | Collatz | Conditional model calibration | Deletion ledger | 12 | pending | — | — |
| 945 | C6-0710 | Collatz | Conditional model calibration | Set-union replay | 12 | pending | — | — |
| 946 | C6-0802 | Collatz | Compressed atlas suffix | Exact inclusion census | 12 | pending | — | — |
| 947 | C6-0804 | Collatz | Compressed atlas suffix | Deletion ledger | 12 | pending | — | — |
| 948 | C6-0810 | Collatz | Compressed atlas suffix | Set-union replay | 12 | pending | — | — |
| 949 | C6-0902 | Collatz | Outlier-clock tail | Exact inclusion census | 12 | pending | — | — |
| 950 | C6-0904 | Collatz | Outlier-clock tail | Deletion ledger | 12 | pending | — | — |
| 951 | C6-0910 | Collatz | Outlier-clock tail | Set-union replay | 12 | pending | — | — |
| 952 | C7-0105 | Collatz | Affine graph fibre product | Guarded pumping | 12 | pending | — | — |
| 953 | C7-0109 | Collatz | Affine graph fibre product | One-sided transport | 12 | pending | — | — |
| 954 | C7-0206 | Collatz | Profinite closure gap | Limiting countermodel | 12 | pending | — | — |
| 955 | C7-0306 | Collatz | Directed chart monoid | Limiting countermodel | 12 | pending | — | — |
| 956 | C7-0406 | Collatz | Scale covariance | Limiting countermodel | 12 | pending | — | — |
| 957 | C7-0506 | Collatz | Endpoint reparameterization | Limiting countermodel | 12 | pending | — | — |
| 958 | C7-0601 | Collatz | Semigroup normal form | Fibre product | 12 | pending | — | — |
| 959 | C7-0602 | Collatz | Semigroup normal form | Profinite inverse limit | 12 | pending | — | — |
| 960 | C7-0603 | Collatz | Semigroup normal form | Normal-form elimination | 12 | pending | — | — |
| 961 | C7-0604 | Collatz | Semigroup normal form | Affine-semigroup factorization | 12 | pending | — | — |
| 962 | C7-0607 | Collatz | Semigroup normal form | Reparameterized coordinates | 12 | pending | — | — |
| 963 | C7-0608 | Collatz | Semigroup normal form | Controlled gluing | 12 | pending | — | — |
| 964 | C7-0610 | Collatz | Semigroup normal form | Compression lower bound | 12 | pending | — | — |
| 965 | C7-0706 | Collatz | Parity-word pumping | Limiting countermodel | 12 | pending | — | — |
| 966 | C7-1005 | Collatz | Proof-complexity separation | Guarded pumping | 12 | pending | — | — |
| 967 | C7-1009 | Collatz | Proof-complexity separation | One-sided transport | 12 | pending | — | — |
| 968 | C7-0205 | Collatz | Profinite closure gap | Guarded pumping | 11 | pending | — | — |
| 969 | C7-0209 | Collatz | Profinite closure gap | One-sided transport | 11 | pending | — | — |
| 970 | C7-0305 | Collatz | Directed chart monoid | Guarded pumping | 11 | pending | — | — |
| 971 | C7-0309 | Collatz | Directed chart monoid | One-sided transport | 11 | pending | — | — |
| 972 | C7-0405 | Collatz | Scale covariance | Guarded pumping | 11 | pending | — | — |
| 973 | C7-0409 | Collatz | Scale covariance | One-sided transport | 11 | pending | — | — |
| 974 | C7-0505 | Collatz | Endpoint reparameterization | Guarded pumping | 11 | pending | — | — |
| 975 | C7-0509 | Collatz | Endpoint reparameterization | One-sided transport | 11 | pending | — | — |
| 976 | C7-0606 | Collatz | Semigroup normal form | Limiting countermodel | 11 | pending | — | — |
| 977 | C7-0705 | Collatz | Parity-word pumping | Guarded pumping | 11 | pending | — | — |
| 978 | C7-0709 | Collatz | Parity-word pumping | One-sided transport | 11 | pending | — | — |
| 979 | C7-0801 | Collatz | Collatz cycle zeta limit | Fibre product | 11 | pending | — | — |
| 980 | C7-0802 | Collatz | Collatz cycle zeta limit | Profinite inverse limit | 11 | pending | — | — |
| 981 | C7-0803 | Collatz | Collatz cycle zeta limit | Normal-form elimination | 11 | pending | — | — |
| 982 | C7-0804 | Collatz | Collatz cycle zeta limit | Affine-semigroup factorization | 11 | pending | — | — |
| 983 | C7-0807 | Collatz | Collatz cycle zeta limit | Reparameterized coordinates | 11 | pending | — | — |
| 984 | C7-0808 | Collatz | Collatz cycle zeta limit | Controlled gluing | 11 | pending | — | — |
| 985 | C7-0810 | Collatz | Collatz cycle zeta limit | Compression lower bound | 11 | pending | — | — |
| 986 | C7-0901 | Collatz | Directed obstruction homology | Fibre product | 11 | pending | — | — |
| 987 | C7-0902 | Collatz | Directed obstruction homology | Profinite inverse limit | 11 | pending | — | — |
| 988 | C7-0903 | Collatz | Directed obstruction homology | Normal-form elimination | 11 | pending | — | — |
| 989 | C7-0904 | Collatz | Directed obstruction homology | Affine-semigroup factorization | 11 | pending | — | — |
| 990 | C7-0907 | Collatz | Directed obstruction homology | Reparameterized coordinates | 11 | pending | — | — |
| 991 | C7-0908 | Collatz | Directed obstruction homology | Controlled gluing | 11 | pending | — | — |
| 992 | C7-0910 | Collatz | Directed obstruction homology | Compression lower bound | 11 | pending | — | — |
| 993 | C7-0605 | Collatz | Semigroup normal form | Guarded pumping | 10 | pending | — | — |
| 994 | C7-0609 | Collatz | Semigroup normal form | One-sided transport | 10 | pending | — | — |
| 995 | C7-0806 | Collatz | Collatz cycle zeta limit | Limiting countermodel | 10 | pending | — | — |
| 996 | C7-0906 | Collatz | Directed obstruction homology | Limiting countermodel | 10 | pending | — | — |
| 997 | C7-0805 | Collatz | Collatz cycle zeta limit | Guarded pumping | 9 | pending | — | — |
| 998 | C7-0809 | Collatz | Collatz cycle zeta limit | One-sided transport | 9 | pending | — | — |
| 999 | C7-0905 | Collatz | Directed obstruction homology | Guarded pumping | 9 | pending | — | — |
| 1000 | C7-0909 | Collatz | Directed obstruction homology | One-sided transport | 9 | pending | — | — |
