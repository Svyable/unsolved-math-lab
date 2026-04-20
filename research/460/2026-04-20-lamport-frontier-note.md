# Erdős Cross-Problem Frontier Note (Lamport style) — 2026-04-20

## 0. Purpose and status
This note translates the supplied problem-context graph into a Lamport-style research artifact:
- **State**: engines, bridge lemmas, explicit implication links, and priority clusters.
- **Safety obligations**: claims that must remain tagged as conjectural until proved.
- **Progress obligations**: concrete next lemmas whose discharge would propagate across multiple Erdős problems.

Status labels used below:
- **[proved]** = established theorem in our local corpus (none asserted here without citation).
- **[heuristic]** = plausible route based on structural analogy.
- **[speculative]** = unvalidated and potentially false.

---

## 1. System model

### 1.1 Engines (state components)
We treat each engine as a reusable transformation type.

1. `additive_combinatorics`
2. `sidon_Bh_structure`
3. `additive_basis_density`
4. `prime_distribution_patterns`
5. `valuation_binomial_factorial`
6. `multiplicative_images_density`

### 1.2 Bridge lemmas (transition edges)
- `distinct_subset_sums <-> dissociated_set_bound`
- `progression_free_bound_rkN -> divergent_reciprocal_AP_problem`
- `prime_AP_theorem -> consecutive_prime_AP_relaxation`
- `non_dividing_set -> non_averaging_set`
- `perfect_difference_extension -> Sidon_extension`
- `Kummer_carry_lemma -> binomial_squarefree/base_digit`

### 1.3 Explicit links from source file (hard constraints)
- “3 uses rk(N); linked to 219”
- “141 linked to 219”
- “44 implied by 707; 44 implies 329”
- “131 bounded via 186”
- “373 would follow from largest-prime-factor statements”
- “376 equivalent to simultaneous digit restrictions via Kummer”

---

## 2. Invariants (Lamport-style safety)

### I1. Provenance invariant
Every nontrivial edge in the context graph must carry `(source, status)` metadata before entering any "proof sketch" section. **[policy]**

### I2. Separation invariant
Public-facing exposition must separate:
- theorem statement,
- proof sketch,
- speculation.
No speculative edge may be rendered as theorem text. **[policy]**

### I3. Monotone promotion invariant
A claim can move only upward in the ladder:
`raw note -> structured conjecture -> tested heuristic -> proof sketch -> formal/audited proof -> public exposition`.
No skipping from raw note directly to theorem dashboard. **[policy]**

---

## 3. Dependency graph (working draft)

### 3.1 Cluster-level adjacency
- `sidon_cluster [30,39,41,44,241,324]`
  - likely engine support: `sidon_Bh_structure`, `additive_combinatorics`
  - bridge candidate: `perfect_difference_extension -> Sidon_extension` **[heuristic]**

- `additive_basis_cluster [9,11,28,32,36,358]`
  - likely engine support: `additive_basis_density`, `additive_combinatorics`
  - bridge candidate: `distinct_subset_sums <-> dissociated_set_bound` **[heuristic]**

- `prime_cluster [3,17,141,219,233]`
  - hard links: `3 -> 219`, `141 -> 219`
  - likely engine support: `prime_distribution_patterns`
  - bridge candidate: `prime_AP_theorem -> consecutive_prime_AP_relaxation` **[heuristic]**

- `valuation_cluster [175,373,376,377,1094]`
  - hard links: `373 <- largest-prime-factor statements`, `376 <-> simultaneous digit restrictions via Kummer`
  - likely engine support: `valuation_binomial_factorial`, `multiplicative_images_density`
  - bridge candidate: `Kummer_carry_lemma -> binomial_squarefree/base_digit` **[heuristic]**

### 3.2 Cross-cluster propagation candidates
1. **Largest-prime-factor spine**:
   `large_prime_factor_n(n+1) -> factorial_sum_finiteness`
   and separately supports problem `373`. **[heuristic]**

2. **Wieferich-information spine**:
   `Wieferich_prime_information <-> squarefree_plus_power_of_two`
   potential feed into valuation cluster constraints. **[speculative]**

3. **Problem 44 relay**:
   `707 -> 44 -> 329` gives a potentially high-leverage relay edge for sidon/difference-set methods. **[heuristic]**

---

## 4. Frontier obligations (next proof obligations)

We define obligations as Lamport-style pending actions that preserve invariants while increasing reach.

### O1 (Prime hub normalization)
Create exact formal statement cards for problems `3`, `141`, `219`, `233`, with explicit map of which parameter `rk(N)` appears in #3 and how that parameter interfaces with #219.
- Expected effect: converts ambiguous hub edges into typed morphisms. **[structured conjecture target]**

### O2 (Sidon relay extraction)
Isolate the minimal theorem from #707 needed to imply #44, then decompose #44 ⇒ #329 into one or more reusable bridge lemmas.
- Expected effect: reusable Sidon extension template for `30/39/41/241/324`. **[tested heuristic target]**

### O3 (Valuation digit-equivalence formal package)
Write a definition sheet for "simultaneous digit restrictions" and prove/verify the exact equivalence statement attached to #376 via Kummer carries.
- Expected effect: canonical entry point from valuation combinatorics into squarefreeness subproblems (`373/377/1094`). **[proof sketch target]**

### O4 (Largest-prime-factor transfer lemma)
State and stress-test the transfer:
`LPF(n(n+1)) lower bound family => finiteness of targeted factorial sum family`.
- Expected effect: direct progress on #373 and the explicit `large_prime_factor_n(n+1) -> factorial_sum_finiteness` edge. **[tested heuristic target]**

---

## 5. Lamport-style action table (short horizon)

| Action ID | Precondition | Action | Postcondition | Status |
|---|---|---|---|---|
| A1 | Graph edges listed but untyped | Add statement cards with quantifiers for all explicit links | Each explicit link has domain/codomain signatures | pending |
| A2 | #44 relay known only informally | Split `707 -> 44 -> 329` into atomic lemmas L44.1, L44.2 | Each atomic lemma assigned engine + status tag | pending |
| A3 | Kummer link text-only | Draft definitions for carry-profile vectors and digit windows | #376 equivalence can be machine-checked or falsified | pending |
| A4 | LPF transfer unstated | Build candidate implication schema with counterexample search hooks | Either refined theorem statement or explicit obstruction | pending |

---

## 6. Risks and falsifiers
- `prime_AP_theorem -> consecutive_prime_AP_relaxation` may be too coarse: AP existence need not transfer to local consecutivity constraints. **[speculative risk]**
- `Wieferich_prime_information <-> squarefree_plus_power_of_two` might be one-directional only. **[speculative risk]**
- LPF transfer to factorial-sum finiteness could fail without additional uniformity hypotheses. **[speculative risk]**

For each risk, a falsifier should be logged as either:
1. explicit counterexample family, or
2. proof that additional hypotheses are required.

---

## 7. Immediate implementation checklist
1. Build `problem cards` for all nodes in the four priority clusters with exact quantifiers and variables.
2. Attach `(source, status)` to every edge listed in §1.2 and §1.3.
3. Promote only obligations with passing falsifier checks to "tested heuristic".
4. Keep this note as `structured conjecture` level until at least one obligation reaches proof sketch.
