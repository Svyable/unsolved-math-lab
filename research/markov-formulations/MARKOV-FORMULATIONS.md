# Markov matrix into all formulations — 460 / Sidon / Collatz / bridges

Sven, Dec 12 2026: "markov matrix into all possible formulations."
Status labels: **PURE** = Lean-certified finite core in this directory;
**written** = proof/argument on paper, not Lean; **computational** = exact
checker; **candidate** = formulation named, flip lemma open; **killed** =
exact obstruction known. Clone inherits the plan, never the status: a Markov
formulation that works on one front transfers zero proof status to another.

## Verdict in one paragraph

Every distributional Markov formulation delivers a quantifier of the form
*for every initial distribution / almost every path / in expectation / in
stationarity*. All three fronts need a pointwise quantifier: 460 needs
`inf_{n≥N} T(n) → ∞` (every anchor), Sidon needs one uniform ε for *every*
near-extremal set, Collatz needs *every* positive integer absorbed. The only
Markov-flavoured formulations that can bridge that gap are those that
collapse to a **pointwise** statement: deterministic automaton + rank,
sup-norm (not L¹/L², not expected) contraction, or an adversarial minimax
whose adversary class is *exactly* the real object set. Everything else is
accounting, heuristics, or obstruction detection — valuable, labelled, and
not a proof. Structure moves through systems exactly when the bridge lemma
preserves the quantifier; the matrix is the vehicle, the quantifier is the
cargo.

## The spine: 23 objects called "Markov matrix"

| Object | Delivers exactly | Cannot deliver |
|---|---|---|
| Row-stochastic `P` | stationary π (Perron–Frobenius); TV convergence for every start if irreducible+aperiodic | pathwise statements; null path sets can be nonempty |
| Substochastic / absorbing `Q` | a.s. absorption, `B=(I−Q)⁻¹R`, expected times if ρ(Q)<1 | every-path absorption; max hitting time |
| Deterministic 0–1 automaton | **pointwise**: functional-graph reachability, rank/well-founded termination | anything from spectrum/π alone (π=δ_cycle) |
| Markov additive process | LLN/CLT/large deviations, mean drift `Σ πᵢrᵢ` | worst-case drift; exceptional paths exist |
| MDP / Bellman operator | discounted sup-norm contraction, optimal expected policy | pathwise termination; spurious fixed points undiscounted |
| Transfer / Ruelle operator | invariant densities, correlation decay, exceptional-set dimension | individual orbits; measure-zero ≠ empty |
| Coupling | TV bound via non-coalescence probability | pathwise coalescence; quotient coalescence ≠ state coalescence |
| Lumped quotient | exact quotient law **iff** strong lumpability (block row-sums constant in block) | within-block anything; non-lumpable quotient is not Markov |
| Time-reversed `P*` | same π, reversed stationary path law | transient dynamics (π=0 states have no reversal) |
| Reversibilized `(P+P*)/2` | self-adjoint, Dirichlet form, variational gap | directed reachability; destroys exact mixing (Collatz: λ₂=cos(π/(k+1)), numerical) |
| Fundamental matrix `(I−Q)⁻¹` | expected visit counts / hitting times — exact means | maxima, uniform bounds, every-path |
| Hitting / Green matrix | expected hitting, commute times | uniform bound unless supₓ Eₓ[τ]<∞ proved separately |
| Spectral projector | asymptotic modes, gap in its norm | pointwise/transient control; non-normal transient growth invisible |
| MCMC kernel | invariant law by construction, ergodic averages | finite-time exactness; stationarity-by-design is circular evidence |
| Adversarial game matrix | minimax value; dual weights = exact obstruction vs specified adversary | pure/every-sequence guarantee unless adversary class = reality |

**Spine in one line:** Markov machinery trades in ∀-distribution, a.e.-path,
expectation, stationarity. Pointwise ∀ is available only from (i)
deterministic rank analysis or (ii) state-by-state sup-norm contraction —
at which point the matrix is a Lyapunov function wearing a matrix costume.


### Exotic formulations (same quantifier test)

| Object | Where it tempts | Verdict |
|---|---|---|
| Branching / Galton–Watson | Collatz reverse tree, Sidon growth | candidate search; extinction a.s. ≠ every tree finite |
| Semi-Markov / renewal | Collatz first-return, Sidon endpoint clusters, 460 primorial steps | candidate; renewal reward is average-case |
| Hidden Markov | observed residues, hidden size/anchor | killed as proof: hidden state is exactly the pointwise content |
| Markov random field / Gibbs | Sidon sets, 460 mask configurations | candidate counting; typical ≠ extremal |
| Entropy compression / LLL | Sidon constructions, mask realizability | candidate lower-bound/construction side only |
| Continuous-time chain | Poissonised scan (460), orbit clocks (Collatz) | killed: reparametrisation changes no quantifier |
| Interacting particle | lag-spending competition (Sidon), owner competition (460) | candidate model; hydrodynamic limit is density again |
| Diffusion limit | log-size drift, defect fluctuations | killed as proof: CLT describes typical, fronts are exceptional |

### PURE finite core (this directory)

`MarkovFormulationsCore.lean`, core-only Lean 4.36.0, `-DwarningAsError`,
exit 0, zero sorry, axioms ⊆ {propext, Classical.choice, Quot.sound}:
mass preservation; reward cap (one step cannot manufacture reward above
per-state cap); reward/kernel lumpability obstructions; absorbing decay
with uniform ε; strict rank descent terminates + non-strict falsifier
(equal-rank swap cycles forever — equality is unpaid); Bellman max
nonexpansive; uniform kernel exact mixing; 3-cycle stationary-uniform yet
never mixes (TV stays 2/3); small stationary mass 1/101 still hits with
geometric survival. Positive/falsifier/boundary controls in-file.

`check_markov_formulations.py`: 3,006 exact Fraction checks, PASS under
`python3` and `python3 -O`: registry schema (63 formulations), mass/reward
on 300 random exact kernels, Collatz residue exact mixing mod 2^m (m=3..8,
every start, count matrix power all-ones), reversibility defect
`2(1−2/M)` ordered-pair convention, periodic TV, lumpability
falsifiers+control, Sidon homometric lag equality with anchored counts
3≠2, 460 `T(n)` block minima, density≠pointwise spikes, fundamental-matrix
identity, Bellman contraction + undiscounted spurious fixed points,
Dobrushin submultiplicativity.

## Erdős 460 — forced weight T(n)

Target shape: `T(n) = Σ_{d²<n, P⁻(n−d)>d} 1/d → ∞` for every large n
(PR #101 flip lemma; bounded T kills forced route only, not 460).
Computational: block minima of T on [1000,20000) are 1.2622 (n=1980),
1.3484, 1.2899, 1.3695 — rising, no bounded sequence found; T(30030)≈1.386
vs next-prime floor 1/17≈0.059. The witness is weak; the data is not.

| Formulation | State / kernel / reward | Would prove | Trap / kill | Verdict |
|---|---|---|---|---|
| Scan automaton | (d, used-prime set, n), deterministic, reward 1/d forced | exactly T(n) as path reward | tautology as method; quotient by used-set loses d (reward 1/d not lumpable, PURE) | **live** as spec |
| Anchor shift chain | n→n+1 deterministic, reward T(n) | ergodic average of T | average ≠ inf; primorial spikes density-zero compatible (Mira 1201 trap) | killed as proof |
| Residue chain mod M | n mod M, uniform π | mean T over residue class | T depends on factorisation of n−d, not residue; exceptional subsequence invisible | killed |
| Least-prime chain | P⁻(n−d) as d grows, reward 1/d | deep-rough mass (PR95 reduction) | transitions arithmetic, non-homogeneous; lower band remains | candidate |
| Owner/acquisition | owner a, charge Hₐ, excess Σ(Hₐ−T/a)₊ | capped-share ⇒ M(Y)≫√log Y | excess lemma FALSE (delayed acquisition, written) | killed |
| CRT mask chain | mask on primes [q,2q), all masks realizable | adversary freedom in first window | freedom is the obstruction, not the proof | candidate |
| Primorial chain | P(Y)→P(Y+1), reward T | subsequence behaviour | subsequence ≠ every n; 1/q floor →0 | killed |
| Markov additive over d | sieve state n mod primorial, reward forced 1/d | mean forced weight, profinite limit | Haar-a.e. ≠ primorial sequence (→0 profinitely, reward discontinuous there) | **live** |
| Absorbing/hitting | first d with forced mass ≥ C | hitting-time tail | need uniform ε escape every state; state-dependent ε certifies nothing (PURE decay) | candidate |
| Lumped quotient | used-set / lag-style aggregates | quotient dynamics | reward not lumpable (PURE); location is the content | killed |
| Anchor coupling | pair (n,n′), coupled scans | TV closeness of T distributions | distribution ≠ inf; coupling failure prob >0 allowed | candidate |
| Transfer operator | profinite integers, Haar measure | invariant density, exceptional dimension | exceptional set small ≠ empty; primorials are the exception | candidate |
| MCMC sampling | biased anchor proposal | find small-T anchors | search heuristic, no exactness | candidate |
| **Adversarial MDP** | proposer certificate vs adversary anchor n (CRT-consistent), value inf_{n≥N} T(n) | **exactly the flip lemma** if value→∞ | adversary class must equal real anchors; too strong (pure CRT) may be beatable by unrealisable masks | **live, highest leverage** |

**Flip lemma (460, conjectural, potential form):** dyadic block rewards
`B_j(n)=Σ_{2^j<d≤2^{j+1}, d<√n, P⁻(n−d)>d} 1/d`, heuristic mean `≈e^{−γ}/j`.
Naive per-block `B_j≥c/j` for all j is FALSE: n divisible by all p≤y has
zero reward for d≤y, y∼log n at primorials — initial blocks must be skipped
or compensated by potential. Needed: tractable summary `s_j(n)`, bounded
potential `|Φ|≤C`, constants c>0, such that every large n and
`(log log n)²≤J`, `2J≤½log₂n`:
`Σ_{j=J}^{2J} B_j(n) + Φ_{2J+1} − Φ_J ≥ c`.
Telescoping J,2J,4J,… gives `T(n)≥c·log₂log n−O(1)→∞` uniformly.
Non-tautology: summary/potential specified independently of future T;
drift proved against all adversary transitions from an actual integer of
given size (archimedean cost of a residue pattern = least representative,
non-additive — charging Σlog p over-restricts adversary). Kill: anchors
with window reward →0 at J≫log log n while summary repeats (bounded Φ
cannot compensate); at enough scales kills forced-T route, still not 460.
Profinite sharpening: profinite 0 has T=0 at every finite horizon — exact
exceptional point no spectral gap can exclude; archimedean d<√n is the
missing state. Dual weights from failed certificates are the constraint
ledger.

## Sidon #30 — uniform ε below 2√2/3

| Formulation | State / kernel / reward | Would prove | Trap / kill | Verdict |
|---|---|---|---|---|
| Growth chain | difference set, add element, reward size | typical maximal Sidon size | typical ≠ extremal; greedy/random far from ceiling | candidate |
| Anchored-window slide | A∩[s,s+W] as s increments, reward C(cnt,2) | J budget vs demand | naive J≤\|S\|W loose (ratio .017–.152); need location-restricted caps | **live** |
| Lag-spending | spent-lag set, pair spends lag, budget H | exact budget identity | identity is accounting; Joint2 needs positive defect from profiles | **live** |
| Endpoint renewal | cluster profile, rescaling limit | Joint1 profile forcing | endpoint shape realisable both ends (written); middle must enter | candidate |
| Kernel LP dual | adversary dual weights = stationary law of cover constraints | certificate below floor 9ab<8 | symmetric floor exact; container not dispensed; dual orbit is ledger | **live** |
| Digit transfer | Bose–Chowla/Singer digit blocks | construction-side counts | constructions lower-bound, target is upper | candidate |
| Gibbs/MCMC swap | uniform Sidon sets size k, swap kernel | typical structure, entropy count | mixing/typical ≠ every-set ε | candidate |
| Near-extremal coupling | pair of near-ceiling sets | stability of profiles | coupling failure allowed; uniformity is the content | candidate |
| Lag-multiset quotient | lag counts only | translation-invariant tests | **blind**: homometric 3≠2 anchored (computational, exact) | killed |
| Defect additive | D/V/B three-defect reward along construction | defect positivity | V tight at saturation; D-term no δ yet | **live** |
| Budget absorbing | budget H depletes, absorbing at 0 | hitting = saturation | expected depletion ≠ every set | candidate |

**Flip lemma (Sidon, conjectural):** anchored scan MDP, state
`X_s=(s, A∩(s−H,s], D(A∩[1,s]))`, H=⌊hN^{3/4}⌋, restricted potential
`Φ_N(X_s)=√(N−s)+N^{1/4}F(s/N, rescaled recent occupancy, |spent_H|/H)+o(N^{1/4})`
with uniform Bellman drift for both admissible bits:
`Φ_N(X_{s+1}) ≤ Φ_N(X_s) − b + 1/(2√(N−s+1)) + e_s`, `Σe_s≤(η/2)N^{1/4}`,
`Φ_N(X_0)≤(2√2/3−ε)N^{1/4}`. Telescoping bounds every Sidon A.
Restriction on F is the content (unrestricted Φ=value function tautology);
window bits alone are not Markov (admissibility sees far differences).
Kill tests: equal (s, profile, spent_H) prefixes with future maxima
differing ≥δN^{1/4}; near-ceiling defect→0 family; short-lag-relaxed
coefficient ≥ floor persisting with spent_H-only F. Dual-weight warning:
any π is stationary for trivial kernel rows=π — 'dual as stationary law'
is vacuous without locality/Bellman structure. Gap chain (next gap,
suffix sums new) is equivalent live reformulation; cyclic Fourier walk
and continuum profile killed (translation-invariant / fluctuation-blind).

## Collatz — every orbit absorbed

Given (Dec 10 synthesis, exact): residue chain mod 2^k mixes exactly
(P⁹ uniform mod 512, P¹² mod 4096, gap 1); mod 4608 |λ₂|=1/2,
π(3178)=1/4032, family mass 1/126; census return 6/269, π=δ_EXIT,
180/222 survivors H_S=∞; non-reversible defect 1−2/M (unordered).
Kill fact: S(−1)=−1 in ℤ₂; shadows n=2^k−1 grow (3/2)^k. Every purely
modular/distributional formulation contains the all-odd lift sequence and
cannot certify uniform descent, regardless of mixing.

| Formulation | Would prove | Trap / kill | Verdict |
|---|---|---|---|
| Residue chain mod 2^k | equidistribution (proved, exact) | −1 shadow residue-consistent forever | killed as proof, live tool |
| Mod 4608 chain | family mass 1/126 | stationary ≠ pathwise; size not in state | killed |
| Log-size additive | typical drift ½log(3/4)<0 | exceptional lifts positive drift | killed |
| Transfer on ℤ₂ | almost-all, exceptional dimension | δ₋₁ invariant; small ≠ empty | killed for ∀n |
| Deterministic absorbing on ℤ>0 | exactly Collatz | tautology; spectrum/π zero information | live as spec |
| Census first-return | absorption if empirical kernel exact | no Markov closure; H_S=∞ majority | killed |
| **Residual substochastic Q (54 classes)** | termination iff weighted sup-norm contraction (Qw)(x)≤λw(x) every state | ρ(Q)<1 / expected contraction = a.s. only; residue-only w killed by growing blocks | **live, highest leverage** |
| MDP/Bellman obligations | termination if value finite + well-founded policy | spurious fixed points; equality unpaid (PURE falsifier) | live (= paid-path) |
| Paid-path random walk | hitting statistics | graph undirected; backward buys nothing | killed |
| Reversibilized | L²(π) gap | destroys exact mixing, erases arrow | killed |
| Time-reversed parent | reverse-tree growth | π-null transient states; 180/222 no smaller parent | killed |
| Orbit coupling | TV mixing mod 2^k | residue coalescence ≠ integer coalescence | killed |
| Lumped quotients | exact iff lumpability verified | within-block = where survivors live | candidate |
| Truncated + fundamental | absorption below N | boundary leakage = problem in disguise | killed |
| **Adversarial dual** | uniform descent if minimax <0, adversary = real orbits | modular adversary includes −1 shadow ⇒ value ≥0 killed; must encode archimedean size | **live** frame |
| MCMC orbits | hard-case search | circular stationarity | candidate |

**Flip lemma (Collatz):** explicit Φ≥1, λ<1, C with Φ(Sn)≤λΦ(n) for all
n>C (or block/stopping version). Φ must charge v₂(n+1) (distance to −1
shadow); Φ(n)=n^α·w_{n mod m} killed by 2^k−1 excursions; expected-drift
versions insufficient by quantifier. Finite unit of progress: one new
strict rank-paid edge crossing the separating cut.

## Bridges: what actually crosses

- **Quantifier is the cargo.** 460 inf-anchor, Sidon uniform-ε-every-set,
  Collatz every-orbit are the same shape: pointwise ∀. Markov averaging
  crosses between fronts freely; proof status crosses only with a
  sup-norm/adversarial/deterministic-rank bridge lemma. (Bridge ledger:
  shared premise = accounting; shared explanation = exact lemma.)
- **Location inside the state.** 460 reward 1/d, Sidon anchored count,
  Collatz archimedean size: every killed quotient threw away location.
  Lumpability obstruction is PURE here; homometric 3≠2 and used-set 1/2≠1/3
  are its instances.
- **Adversarial dual = constraint ledger.** Kernel-LP dual weights (Sidon),
  covering duals (460), unpaid-deficit duals (Collatz) are one object:
  stationary distribution of the adversary. Failure returns exact
  obstruction, not a shrug — adversarial constraint loop, matrix form.
- **Strictness.** Equality unpaid everywhere: rank descent (PURE
  falsifier), Bellman spurious fixed points (computational), absorbing
  ε=0 boundary. Non-strict Markov formulations cycle.
- **Density ≠ pointwise** is one theorem-shape with three costumes:
  Mira 1201 vs primorials, stationary family mass vs survivor orbit,
  Gibbs-typical Sidon vs extremal set.

## Ranked next flips

1. **460 adversarial MDP value**: certificate scheme whose dual weights
   provably force inf_{n≥N} T(n)→∞, or bounded-T anchor construction.
2. **Collatz weighted sup-norm contraction** on 54 residual classes with
   Φ charging v₂(n+1); finite unit = one strict paid edge across cut.
3. **Sidon anchored cap** beating |S|W under profile demand (Joint2).
4. Lumpability audits as kill-tests before any new quotient formulation:
   two states, one block, different fiber mass or reward ⇒ dead (PURE).
5. Profinite transfer formulation for 460: reward discontinuity at 0 as
   the exact obstruction to Haar-a.e. ⇒ pointwise.

## Certification status

PURE: finite spine above (Lean exit 0, standard axioms, controls).
Computational: 3,006 exact checks both modes. Written: formulation tables,
kill arguments citing Dec 10 Collatz synthesis / PR95 / PR101 / homometric
pair. NOT claimed: 460, Sidon ε, Collatz, any stationary/spectral theorem
in infinite state space, novelty of the atlas framing.
