# Leapfrog plan: from three Palomar entries to the next registered result

2026-12-15 (America/Chicago). ProofBot research plan. This is a planning document, not a proof and not a "solved" claim. Every "proved" below means a Lean theorem with a Palomar record or a sorry-free module on a named branch. "Sketch" means a written argument that nobody has audited.

## 1. What "the Proof Atlas" is

Best match: **ProofAtlas**, https://proofatlas.ai/ ("AI-first formal mathematics"). It was the only result for "Proof Atlas" with Lean or formal proofs. Our repos (erdos-514, unsolved-math-lab, code search across Svyable) never mention the term, so this identification is an inference.

Here is what the site says about itself (checked 2026-12-15). It has 147 theorem families, 177 recorded Lean declarations, 2,503 first-party Lean files and 549,155 Lean lines. It has 268 research workspaces, including 236 open conjectures, and 1,129 "ready tasks". It is a read-only beta, and its showcase results credit Lech Mazur. Its "nine outcomes" include a Lean-checked Sendov proof candidate (acceptance review open), Collatz density and log-time descent results, a Jackson counterexample, and a Moser worm lower bound. It also labels its Riemann Hypothesis workspace "Proved — direct formal proof". That label is the site's own claim, and we have not verified it.

**Coverage of our ground:** none that I found. Its sitemap (752 URLs, 269 collaboration workspaces) has no workspace, formalization or library page for Erdős #514, #1218, #1115, growth of entire functions, partition relations of infinite cardinals, or cardinal characteristics. The closest neighbours are the workspaces erdos-hajnal-conjecture, erdos-rado-sunflower-conjecture and sendov-conjecture, plus Mathlib library pages for the maximum modulus principle and the uncountability of the continuum. Caveat: I matched URLs and page headings only. I did not search the full text inside each workspace.

Another candidate is https://github.com/techno-optimist/erdos-frontier-atlas, but it is an empty-looking repo with 0 stars.

**Takeaway.** ProofAtlas is broad and shallow on Erdős problems, and it is absent from 514 and 1218. To beat it here, we need depth: exact characterisations that it cannot reproduce by collecting formalizations.

## 2. Frontier map

### Palomar, our entries (author Sven Hardy Benson; 4 total)

| Entry | Proved (Comparator targets) | Toolchain / repo |
|---|---|---|
| PALOMAR-2026-12-08-000043 | erdos_514.parts.i (Boas path), variants.hayman, parts.iii (no ε-power path), variants.fixed_comparison, variants.cardinal_threshold | 4.35.0-rc2, Svyable/formal-conjectures |
| PALOMAR-2026-12-08-000076 | exact_cardinal_threshold: min universal comparison menu = 𝔡; small_menu_exact_liminf; small_menu_and_all_powers | 4.35.0-rc2, Svyable/erdos-514-palomar |
| PALOMAR-2026-12-11-000027 | length_variant: one unit-speed superpolynomial escape path with TotalDiskLength γ r ≤ δ·M_f(r)^ε eventually, for all ε,δ>0 | **4.36.0 + Tau Ceti**, Svyable/erdos-514-ii-palomar |
| PALOMAR-2026-12-05-000069 | λ ↛ (κ₀,4,4,…)³ when ℵ₀ ≤ μ < κ₀ and λ ≤ 2^μ (lexicographic); κ⁺ ↛ (κ,4,…)³ when cf κ ≤ μ < κ ≤ 2^μ; 1218 same-first-target variant (ZFC); corrected 1218 when ℵ_β is not a strong limit | 4.35.0-rc2, Svyable/erdos-1218-palomar |

### Nearby Palomar entries by others (fetched)

- 1118 (Boris Alexeev; veljjanoski/erdos1118-palomar).
- 1117 (Yao Xu; cadamcat/max-modulus-points-lean4).
- 70, the Erdős–Rado relation 𝔠 → (ω+n,4)³ (nyapicom).
- 1172 GCH parts (Tokengrinder).
- 597, Baumgartner's relation independent of ZFC (Stone Mele).
- In 03E17: a ZFC Dowker P-space of size ℵ₂, and non(M) ≤ rr (both by Vinicius de Oliveira Rodrigues).

The 03E17 listing has only 4 entries, two of them ours. Cardinal characteristics meeting analysis is thin territory.

### erdosproblems.com

- **#514** has three unlabelled questions, and the page was last edited 18 Jan 2026. It records only Boas for the first part and has no status for the length or fixed-function questions.
- **#1218** is open under GCH at β = ω_{ω+1}.
- **#1115** is a neighbour, disproved by Gol'dberg–Eremenko.

### google-deepmind/formal-conjectures (read-only)

- 514: parts.i, parts.iii and fixed_comparison are solved. parts.iii and fixed_comparison link to 000043.
- **variants.length_bound** is tagged "research solved" but carries **no formal_proof link**, although 000027's docstring states equivalence with it.
- variants.cardinal_threshold is not upstream.
- 1218: erdos_1218 is open (GCH). variants.same_first_target links to 000069.

### Our repos (strict status)

- **erdos-514 main:** Erdos514/TukeyThreshold.lean has four_thresholds, which is sorry-free:
  - comparison side: weak = 𝔟, universal = 𝔡;
  - function side: strongResist = 𝔟, weakResist = 𝔡.

  Its comparator config (comparator-threshold-spectrum.json) and workflow exist, and it is **not registered**.
- **erdos-514 #104 (draft):** the envelope classification, research/UniversalLengthEnvelopes.md.
  - **Theorem A** (single envelope): H works for every f ⇔ H ≥ c·x^α eventually. The converse direction (weak H fails) is proved in Lean: theoremA_radial_divergence, theoremA_not_length_bound, radial_length_lower_bound. Two parts are open: the forward direction (3)⇒(2), which "needs the classical weighted escape path", and the packaging.
  - **Theorem B** (weak menus need exactly 𝔡): written, and entirely open in Lean.
- **erdos-1218-palomar:**
  - #15 (merged): block/shift lift, conditional on GCH.
  - #16 (open draft): pair premise at ℵ_β under GCH below β.
  - #14 (merged): BNTP obstruction.
  - The frontier memo names the exact wall: Theorem A′(ii), the bounded common zero-neighbourhood condition, which BNTP refutes under A′'s own hypotheses. No stepping-up route is left open.

## 3. Ranked leapfrog targets (ranked by whether one lemma changes the outcome)

### T1 (top pick): exact length-envelope classification for 514(ii), unconditional

**Key observation.** The "classical weighted escape path" that blocks Theorem A (3)⇒(2), and Theorem B's upper bound, is exactly what PALOMAR-2026-12-11-000027 already proves. length_variant gives L_γ(r) ≤ δ·M_f(r)^ε for all ε,δ>0 on one path. The two halves live in different packages (4.35-rc2 root vs. the 4.36 Tau Ceti package), and nobody has connected them.

**Target statements.** H : [1,∞) → (0,∞), with no regularity assumed.

- **A.** The following are equivalent:
  1. For every transcendental entire f, some escaping unit-speed path has TotalDiskLength γ r = O(H(M_f r)).
  2. The same holds with little-o, on a superpolynomial path.
  3. There are c, α > 0 with H(x) ≥ c·x^α eventually.
  4. liminf log H(x)/log x > 0.
- **B.** The least size of a universal menu of weak envelopes equals minimumDominatingCardinal (𝔡).
  - The lower bound holds for arbitrary oscillating weak H, and a single order-zero f with a straight superpolynomial ray defeats the whole smaller menu.
  - The upper bound is attained by nondecreasing divergent subpower envelopes with little-o.

**Decisive lemma.** forward_of_power_lower_bound : LengthStatement → (∃ c α > 0, ∀ᶠ x, c·x^α ≤ H x) → little-o universality of H. It takes ε := α and δ := δ'·c and is a few lines. The same lemma, applied per f, gives B's threshold sequence q_f(n), with A(x) ≤ x^{1/n}/n for x ≥ q_f(n). That makes B's upper bound a pure ≤* argument.

**Reuses:**
- length_variant (000027).
- EnvelopeWindows, from #103 and #104: seriesOrderIso, the inverse bounds, theoremA_not_length_bound, radial_length_lower_bound.
- minimumDominatingCardinal and the SectorSpikes dominating API (000076).

**Engineering.** Build it in one 4.36 + Tau Ceti package, a new module in erdos-514-ii-palomar, or a fresh erdos-514-envelopes-palomar. The roadmap records that the root sources needed only four version-neutral edits to compile on 4.36, so porting EnvelopeWindows should be routine.

**Why it beats the competition.** It turns our (ii) entry from "x^ε works" into an exact iff plus a cardinal threshold. That mirrors 000076 for (iii). ProofAtlas has nothing here. formal-conjectures has only a sorry'd big-O length_bound.

**Feasibility.** A: high, roughly 1–3 agent-days after the port. B: medium, 1–2 weeks (the k_h/P_h/H_h envelopes plus the diagonal lower bound). **Repo:** erdos-514-ii-palomar or a new sibling.

**Caveats.** UniversalLengthEnvelopes.md says a targeted search found no exact antecedent, but priority is not established. It needs independent review before any novelty wording.

### T2: Galois–Tukey picture for 514(ii), so that both parts reduce to eventual domination

**Target.** The four function-side and comparison-side numbers for length envelopes, each equal to 𝔟 or 𝔡, mirroring four_thresholds. Example: the least size of a family of transcendental entire functions with no common weak envelope is 𝔟.

**Sketch (mine, unaudited).**
- f ↦ q_f (from T1's lemma) and g ↦ f_g (the Lemma 2 series with R_n built from g) form a Tukey pair.
- "H works for f_g ⇒ g ≤* h_H" is the existing witness argument.
- "h ≥* q_f ⇒ H_h works for f" is B's upper bound.

**Combined headline candidate.** "The growth-comparison relation of Erdős 514(iii) and the length-envelope relation of 514(ii) are both Tukey-equivalent to (ℕ^ℕ, ≤*)." That is a structural statement no collection-style project produces.

**Decisive lemma.** The (ii)-side Tukey morphism pair. **Reuses** T1 and TukeyThreshold's structure.

**Feasibility.** Medium, about 1 week after T1. The intermittent (limsup) variants need careful quantifiers. **Repo:** same as T1.

### T3: register four_thresholds, which is already proved

It is strictly stronger than 000076: it adds the 𝔟 rows and feasible-size spectra. No new lemma is needed, only shipping.

- erdos-514 uses SHA-256 object IDs, and the doc itself requires a clean SHA-1 publication snapshot, exact replay, con-ron and NanoDa.
- The fastest certain gain, but low leverage.
- **Option:** hold it and register T1+T2+T3 as one "Tukey classification of Erdős 514" entry.

### T4: upstream bookkeeping (cheap visibility)

Propose a formal-conjectures PR adding formal_proof using lean4 at PALOMAR-2026-12-11-000027 to erdos_514.variants.length_bound. That is the same pattern parts.iii got for 000043. Before proposing it, check exact statement fidelity: 000027 is little-o for all ε,δ, and upstream is big-O with C for each ε. Their stated equivalence must hold as written.

Read-only for us; this needs Sven's go-ahead.

### T5: 1218, no target recommended now

The registered ZFC results already cover every non-strong-limit case. The GCH core sits at a singular strong limit of cofinality ℵ_{ω+1}, the 1965 Erdős–Hajnal–Rado edge case. Our own BNTP result kills the A′ stepping-up route. No single lemma flips it, and a new triple-colouring idea is needed.

Recommendation: keep it a low-burn track and land #16 as a conditional record. Don't spend leapfrog effort here.

## 4. Order of work

1. Port EnvelopeWindows to the 4.36 + Tau Ceti package. Prove forward_of_power_lower_bound and close Theorem A.
2. Theorem B (upper bound via q_f; lower bound via the dominating API).
3. The T2 Tukey pair.
4. One Palomar registration bundling T1–T3. Submission is Sven's call.

Rules throughout: standard axioms only, Comparator plus independent replay, and no priority or "solved" wording without review.

## Sources checked

- Palomar data API (data.palomar-registry.org): entries 000043, 000076, 000027, 000069; subject lists 30D15, 30D20, 03E17, 03E02, 03E05, math.CV.
- https://proofatlas.ai/ and its sitemap.
- erdosproblems.com/514, /1218, /1115.
- formal-conjectures ErdosProblems/514.lean and 1218.lean (main).
- Svyable/erdos-514 main at c4cb3f9a… and #104.
- Svyable/erdos-1218-palomar PRs #14–#17 and research/FRONTIER-2026-12-06.md.
