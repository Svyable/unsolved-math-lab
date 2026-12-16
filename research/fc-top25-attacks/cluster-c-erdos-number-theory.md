# FC top-25 attacks — Cluster C: Erdős number theory

Setup Dec 16, 2026 (Sven pasted ranked FC sorry list, "setup our
attacks on these lemmas"). Source pin:
`google-deepmind/formal-conjectures@599cfdfc8758de33186b134b3da34563305b7e9c`
(2026-12-07). Live main checked Dec 16 ~07:15 CST:
`498eb19b85f394eab719c8fc271bc37ca251569b`; the six files below are
byte-identical to the pin except 418, where `variants.soln` gained a
Palomar formal-proof link (`PALOMAR-2026-12-14-000071`). All target
theorems are still `sorry` in FC. Exact labels throughout: no open
conjecture is dressed as solved; novelty is gated on prior-art audit.

## Ranked matrix (leverage = one lemma flips outcome soonest)

| Rank | Target | FC category | Math status | Smallest flip lemma | Kill / falsifier |
|---|---|---|---|---|---|
| 1 | #1142 infinitude | research open, question, AMS 11 | Open; examples 4,7,15,21,45,75,105 only; none ≤2^44 (Mientka–Weitzenkamp 1969); Vaughan density bound; expected finite, 105 largest | **LANDED**: covering obstruction + `2145 ∣ n` for n>4109 (Svyable/500#198) | A new example n>105 kills finitude expectation and proves nothing about infinitude; cover fails for non-primitive-root primes (q=7 proved) |
| 2 | #313 infinitude | research open, question, AMS 11 | Open; primary pseudoperfect numbers, 8 in FC file, more reported 2026 (Wang arXiv:2605.21518 CLAIM/preprint, conditional Bateman–Horn infinitude) | Equivalence `m = ∏ P` + inheritance step (m+1 prime ⇒ m(m+1) solution) in Mathlib | Inheritance needs m+1 prime — Euclid-style iteration stalls at composite m+1 (1806+1=1807=13·139); no unconditional prime supply |
| 3 | #709 order of f(n) | research open, question value, AMS 11; `answer := sorry` | Open; Erdős–Surányi (log n)^c ≪ f(n) ≪ n^{1/2}; van Doorn lower bound (log n)/(log log n) via #711 (FC-cited, Integers 2026) | Formalize a solved variant bound, or exact small-n optimal multiplier via matching certificate | Hall-type obstruction: large primes in A force distinct large multiples; naive greedy/Hall counting loses √n factor — that gap IS the problem |
| 4 | #710 asymptotic f(n) | research open, question value, AMS 11; `answer := sorry` | Open; Erdős–Pomerance 1980: (2/√e+o(1)) n√(log n/log log n) ≤ f(n) ≤ (1.7398…+o(1)) n√(log n) | Formalize EP lower-bound skeleton (smooth-number counting) or exact f(n) small n | √log log n factor gap is smooth-number distribution (Hildebrand–Tenenbaum territory); elementary matching cannot close it |
| 5 | #418 main + variants | main **research solved**; odd/density research open | Main solved Browkin–Schinzel 1995 (2^k·509203 noncototients), Lean-formalized by Alexeev (FC formal_proof link), `variants.soln` Palomar-registered by others Dec 14. Odd noncototient + positive density OPEN; count ≥ (1/2+o(1))x/log x (Luca) | Density: upgrade x/log x counting to positive lower density — needs new idea; odd case is Goldbach-strength | Do NOT re-attack main (solved + registered by others — duplication). Odd case: conditional proof already in FC from distinct-prime Goldbach |
| 6 | #694 Carmichael variant | research open, question, AMS 11 (main + inf_unique research solved) | Carmichael totient conjecture OPEN since 1907/1922; counterexample > 10^(10^10) (Ford 1998); Pomerance sufficient condition; if one unique value exists, positive proportion do (Ford) | Formalize Klee cascade step: unique preimage m ⇒ p²∣m for forced primes p (first rungs 2²·3²·7²·43²) | Cascade never terminates by itself — it only raises the bound; Pomerance condition needs prime supply in arithmetic progressions (Linnik-strength inputs, cf. FC main note) |

## Per-target specs (Lamport: exact statement, negation, win/falsifier/wall)

### 1. Erdős #1142 — `Erdos1142.erdos_1142` (impact 82.5)

Exact FC statement (`FormalConjectures/ErdosProblems/1142.lean`):

```lean
def Erdos1142Prop (n : ℕ) : Prop :=
  2 < n ∧ ∀ k, 0 < k → 2 ^ k < n → (n - 2 ^ k).Prime
@[category research open, question, AMS 11]
theorem erdos_1142 : Infinite { n | Erdos1142Prop n }
```

Negation: the set is finite (expected truth: exactly
{4,7,15,21,45,75,105}, Mientka–Weitzenkamp ≤2^44; Vaughan 1973
density bound `exp(-c·logloglog N/loglog N · log N)·N`).
Note the FC statement asserts infinitude — proving the negation
would refute the FC statement as posed; either direction is a win,
neither is close. Discussion-thread claim (unverified): infinitude
would imply infinitely many twin primes — treat as CLAIM until the
exact implication is written.

Sven adjacency (real bridge): 460 sieve/covering machinery —
residue covering is the same shape as rough-number suppression:
one prime modulus kills a whole residue class of candidates.
Exact lemma landed (Svyable/500#198, core Lean v4.36.0, exit 0,
axioms [propext, Quot.sound], checker PASS python3/-O):

- `dvd_of_cover`: powers 2^k (1≤k≤t) covering all nonzero residues
  mod prime q + Prop1142 n + room 2^k+q<n ⇒ q∣n.
- `dvd_2145_of_prop1142`: n>4109 ⇒ 2145∣n.
- Falsifiers: `no_cover_7`, `boundary_105_not_dvd_11`,
  `not_prop1142_106`; positive control `prop1142_105`.

Next dispatch: (a) uniform primitive-root family (19,29,37,53,59,61,
67,83,…) as one theorem schema + partial-residue subgroup
constraints for q=7,17,23 (2^k confined to ⟨2⟩⊂(Z/q)× forces
n mod q ∈ ⟨2⟩∪{0}); (b) FC-facing bridge: decidable Prime ≃
Nat.Prime, restate in Mathlib in Svyable/500 `research/` or FC fork
branch (upstream PR = Sven yes); (c) computational exclusion
certificate past 2^44 only with exact label COMPUTATIONAL and a
replayable checker — prior-art audit first (OEIS A039669, primepuzzles,
2026 discussion claims of checks to 2^120 are CLAIM, unverified).
Kill criterion: if subgroup constraints + primorial forcing do not
thin candidates below search feasibility at the next rung, stop —
the uniform statement is twin-prime-hard, do not burn on it.

### 2. Erdős #313 — `Erdos313.erdos_313` (impact 78.0)

```lean
def erdos313Solutions : Set (ℕ × Finset ℕ) :=
  {(m, P) | 2 ≤ m ∧ P.Nonempty ∧ (∀ p ∈ P, p.Prime) ∧
    ∑ p ∈ P, (1 : ℚ) / p = 1 - 1 / m}
@[category research open, question, AMS 11]
theorem erdos_313 : erdos313Solutions.Infinite
```

Math status: clearing denominators forces m = ∏_{p∈P} p, so
solutions ↔ primary pseudoperfect numbers
(1/m + Σ_{p∣m} 1/p = 1, m squarefree); at most one P per m.
FC exhibits 8 (2, 6, 42, 1806, 47058, 2214502422, 52495396602,
8490421583559688410706771261086; note FC docstring cites OEIS
"A54377", other sources A054377 — check before citing).
Wang (arXiv:2605.21518, May 2026, preprint CLAIM): two more
(N9 = 5998279018951962402, N10 = N9(N9+1), N9+1 prime with
Pocklington certificate) + conditional infinitude under a
Bateman–Horn-type hypothesis. Not refereed here; do not cite as
theorem without audit.

Flip lemma (certifiable now, Mathlib): (i) solution ⇒ m = ∏ P;
(ii) inheritance: solution (m,P), m+1 prime, m+1∉P ⇒
(m(m+1), P∪{m+1}) solution; (iii) hence
`erdos_313 ↔ Infinite {n | IsPrimaryPseudoperfect n}` as exact
reduction (FC has both as separate sorries).
Sven adjacency: reciprocal-sum machinery from 460 (exact rational
identities, primorial controls 6→42→1806 is the Euclid chain);
no sieve input needed for the flip.
Adversarial constraint: inheritance is not iteration — m+1 prime
fails at 1806, and prime supply in the needed form is
Bateman–Horn-hard. Kill: any "infinite family" claim that does not
name its prime-supply hypothesis is dead on arrival.
Landing: Svyable/500 `research/Erdos313Reduction.lean` (Mathlib) or
FC fork branch; certification exit 0 / zero sorry / standard axioms /
falsifier: (6,{2,3}) solution, (6,{2,7}) not, inheritance at m=6
gives 42, at m=1806 blocked (1807 composite).

### 3. Erdős #709 — `Erdos709.erdos_709` (impact 79.1)

```lean
def erdos_709.answer : ℕ → ℝ := sorry
@[category research open, question value, AMS 11]
theorem erdos_709 : f =Θ[atTop] erdos_709.answer
```
where `f n = sInf {c | IsAdmissible n c}`: every n-element
A⊆[2,∞), every block of ≥ c·max(A) consecutive integers contains
distinct multiples of all a∈A. FC file already proves API lemmas
(matching_mono_length, works_mono, singleton Works 1 1) and states
solved variants: Erdős–Surányi lower (log n)^c =O(f), upper
f =O(n^{1/2}), van Doorn lower (log n)/(log log n) =O(f) via #711.
Answer unknown — `answer := sorry` means the FC theorem is not yet
a well-posed target; the attackable content is the variants.

Sven adjacency (real, already landed): Svyable/500#186
`research/GigaPrimeBlocks.lean` — large-prime isolation in
distinct-multiples windows for #709/#710 (Mathlib, prime_dvd_label,
distinct_prime_blocks). Matching machinery from #339 (enumeration,
shifted maximizer) is the same bipartite shape: A-side labels,
window-side multiples, Hall obstruction = large-prime blocks.
Flip lemma: exact optimal multiplier IsOptimal n k for small n
(FC defines Works/IsOptimal) via matching certificate + obstruction
certificate, or formalize the Erdős–Surányi upper bound skeleton
f =O(n^{1/2}) (split A at √-scale, greedy + Hall).
Adversarial constraint: A = primes in (M/2, M] forces multiples
2p distinct and spread — any proof ignoring large-prime blocks
loses the √n. Kill: a claimed Θ-answer without matching upper/lower
exponents is not a result; label bounds as bounds.

### 4. Erdős #710 — `Erdos710.erdos_710` (impact 76.5)

```lean
def erdos_710.answer : ℕ → ℝ := sorry
@[category research open, question value, AMS 11]
theorem erdos_710 : (fun n ↦ (f n : ℝ)) ~[atTop] erdos_710.answer
```
f(n) = least L with distinct a_k∈(n,n+L), k∣a_k, 1≤k≤n
(`Erdos711.HasDivisibleDistinctTuple n n L`). FC proves
f(n)≤n²+1, f(10)≤15; solved variants Erdős–Pomerance 1980 bounds
above. Asymptotic formula open; gap factor √(log log n).

Flip lemma: exact f(n) for n beyond 10 by matching certificate
(computational + Lean soundness, #339 pattern), or EP lower-bound
counting lemma (integers in (n,n+L) with a divisor >n/2 are
constrained — smooth/rough split, 460-adjacent).
Adversarial constraint: upper bound constant 1.7398…=√r/(1−r),
e^{−r}=r, comes from saddle-point smooth counts; elementary
matching gives n^{3/2}-scale only. Kill: no asymptotic claim
without closing the √(log log n) gap — that is the problem.
Shared dispatch with #709: one matching-certificate infrastructure,
two statements; clone inherits plan, never status.

### 5. Erdős #418 — `Erdos418.erdos_418` (impact 80.1) — SOLVED, do not duplicate

```lean
@[category research solved, question, AMS 11, formal_proof using lean4 at ".../Erdos418.lean"]
theorem erdos_418 : { (n - n.totient : ℕ) | n }ᶜ.Infinite
```
Browkin–Schinzel 1995: 2^{k+1}·509203 are noncototients
(`variants.soln`, Palomar PALOMAR-2026-12-14-000071, others').
FC already contains the conditional odd case proved from
distinct-prime Goldbach (uses Nat.totient_mul, Nat.totient_prime —
Mathlib totient support verified in-file).
Open variants: `odd_noncototient` (Goldbach-strength),
`density` (positive lower density; known count ≫ x/log x, Luca;
Flammenkamp–Luca six more Riesel-type families give only log x).
Flip lemma: none cheap. Density attack = sieve counting of
2p noncototients upgraded from almost-all-primes to positive
density — analytic, Mathlib sieve thin (460 wall). Rank low;
dispatch only as written-spec / literature audit unless a density
mechanism appears. Kill: re-proving main or soln = duplication,
zero score.

### 6. Erdős #694 Carmichael — `erdos_694.variants.carmichael` (impact 83.1)

```lean
@[category research open, question, AMS 11]
theorem erdos_694.variants.carmichael :
    ∃ n > 0, ∃! m, Nat.totient m = n
```
This is the NEGATION of Carmichael's totient conjecture (1907,
retracted proof 1922): every totient value taken at least twice.
FC main theorem (f_max/f_min ~ e^γ log log x, GPT-5.5 Pro/Price
claim per FC docstring, conditional Lean reduction exists
elsewhere) and `inf_unique` (Erdős: one unique value ⇒ infinitely
many) are category research solved, still sorry in FC.
Known: counterexample m > 10^(10^10) (Ford 1998; Klee 10^400,
Schlafly–Wagon 10^(10^7)); Klee cascade: smallest counterexample
divisible by squares of forced primes, 8 and Fermat primes >3
excluded, reduces to m≡4 mod 8; Pomerance 1974 sufficient
condition; Ford: one counterexample ⇒ positive proportion.

Flip lemma (formalizable, classical): Klee first rungs — if
φ(m)=n has unique solution m then 4∣m, 9∣m, 49∣m, 43²∣m
(partner constructions: replace prime factor p by p−1 factorization
whenever p−1's primes already divide m). Each rung is elementary
totient algebra (Mathlib: totient_mul, totient_prime_pow — verify
names at dispatch). Sven adjacency: totient-adjacent lanes
517/1115 are analytic, not this; real adjacency is only the
partner-construction combinatorics. Adversarial constraint: the
cascade is a bound-raising machine, never a proof; Pomerance route
needs primes p with p−1 smooth in prescribed form (Linnik).
Kill: any finite cascade presented as progress toward proof
without a termination mechanism. Dispatch last; value is a
certified classical formalization, label exactly that.

## Mathlib support (verified / to verify at dispatch)

- Totient: `Nat.totient_mul`, `Nat.totient_prime`,
  `Nat.coprime_primes` used in FC 418 conditional proof — present.
- Primes/divisibility: `Nat.Prime`, `Nat.le_of_dvd`,
  `Nat.dvd_iff_mod_eq_zero` — present (core/Mathlib).
- Sieve / prime intervals / smooth counts: thin (460 wall);
  Bertrand-type prime existence exists in Mathlib, PNT-strength
  inputs do not. #709/#710 upper bounds and #418 density all hit
  this wall; #1142 covering and #313 reduction do not.
- Asymptotics Θ/O/~ notation: FC files use `Asymptotics` — present.

## Landing + certification contract (all lanes)

- Specs: this file, Svyable/unsolved-math-lab
  `research/fc-top25-attacks/` (existing clone only; flagged fresh
  clone = stop/report/no bypass).
- Lean flips: Svyable/500 (`novel/` core-Lean or `research/`
  Mathlib) or existing per-problem repo; branch per lane.
- Certification: pinned toolchain (core lanes lean4 v4.36.0),
  exit 0, `-DwarningAsError=true`, zero sorry/admit/native_decide,
  `#print axioms` ⊆ {propext, Classical.choice, Quot.sound},
  positive/falsifier/boundary controls, independent checker
  surviving `python3 -O`, exact-head CI green.
- Approval boundary: auto-merge own-repo exact-head green,
  mergeable, scope-clear, no stated hold. Palomar submit, FC
  upstream PR, Postprint/arXiv, external messages: Sven explicit yes.

## Dispatch order

1. #1142 uniform primitive-root family + subgroup constraints
   (extends landed #198; cheapest mechanism theorem).
2. #313 reduction + inheritance (Mathlib; exact equivalence of two
   FC sorries).
3. #709/#710 shared matching-certificate infrastructure, exact
   small-n optima; then Erdős–Surányi upper skeleton.
4. #694 Klee cascade first rungs (classical formalization).
5. #418 density: written spec / audit only until a mechanism appears.
