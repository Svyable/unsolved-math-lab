# near_linear_irrationality: Proof Iteration Results

## Metadata
- Iteration: 005
- Target: Erdős Problem 260
- Approach: near_linear_irrationality
- Date: 2026-04-19

---

## Summary

This proof iteration analyzes polynomial and near-polynomial sequences a_n for which a_n/n → ∞ and tests whether current theorems apply. The key finding is that polynomial sequences a_n = n^p (p > 1) are provably irrational via the log-gap criterion, while the slower near-linear cases floor(n log n) and floor(n log log n) fall outside current theorems.

---

## 1. Structured Proof: Polynomial Cases

### Theorem 1 (Polynomial irrationality).

**Statement.** For any polynomial growth sequence a_n = n^p with p > 1, the series
\[
S = \sum_{n=1}^\infty \frac{n^p}{2^{n^p}}
\]
is irrational.

**Proof.** (Lamport-style structured proof)

**Hypothesis (1):** The sequence a_n = n^p satisfies a_n/n → ∞.
  - *Proof:* a_n/n = n^{p-1} → ∞ since p-1 > 0. ∎

**Hypothesis (2):** The gap condition from Proposition 3 (referee enhancement) holds.
  - *Claim:* limsup_{n→∞} (a_{n+1} - a_n)/log_2(a_{n+1}+1) = ∞ > 1.
    - *Proof:* Compute a_{n+1} - a_n = (n+1)^p - n^p = pn^{p-1} + O(n^{p-2}).
    - Also log_2(a_{n+1}+1) = log_2(n^p) + o(1) = p log_2 n + o(1).
    - Therefore:
    \[
    \frac{a_{n+1} - a_n}{\log_2(a_{n+1}+1)} = \frac{pn^{p-1} + O(n^{p-2})}{p \log_2 n + o(1)} \sim \frac{n^{p-1}}{\log_2 n} \to \infty.
    \]
    - Hence the ratio tends to ∞, so certainly > 1. ∎

**Conclusion:** By Proposition 3 (log-gap criterion), S is irrational. ∎

---

## 2. Analysis of Near-Linear Cases

### Theorem 2 (floor(n log n) analysis).

**Statement.** The sequence a_n = ⌊n log n⌋ satisfies a_n/n → ∞ but falls outside the current log-gap criterion.

**Proof.** (Lamport-style)

**Claim (1):** a_n/n → ∞.
  - *Proof:* a_n/n ≈ log n → ∞. ∎

**Claim (2):** The gap ratio does not satisfy Corollary 3.1.
  - *Proof:* Compute:
    \[
    a_{n+1} - a_n = (n+1)\log(n+1) - n\log n + O(1) = \log n + 1 + o(1).
    \]
    \[
    \log_2(a_{n+1}+1) = \log_2(n\log n) + o(1) = \log_2 n + \log_2\log n + o(1).
    \]
    Therefore:
    \[
    a_{n+1} - a_n - \log_2(a_{n+1}+1) \approx \ln n - (\log_2 n + \log_2\log n) + O(1)
    \]
    \[
    = (\ln 2 - 1)\log_2 n - \log_2\log n + O(1) \to -\infty.
    \]
  - The gap criterion requires this to → ∞, but it does not. ∎

**Claim (3):** The Kaneko-Suzuki-Tachiya condition fails.
  - *Proof:* Let N ≈ x/log x. Then:
    \[
    \sum_{a_n < x} a_n \approx \sum_{n \le x/\log x} n\log n \approx \int_0^{x/\log x} t\log t\ dt \approx \frac{x^2}{2\log x}.
    \]
    This is not O(x). ∎

**Conclusion:** floor(n log n) is NOT covered by existing theorems. ∎

---

### Theorem 3 (floor(n log log n) analysis).

**Statement.** The sequence a_n = ⌊n log log n⌋ also falls outside current theorems.

**Proof.** (sketch)

**Claim (1):** a_n/n → ∞ since log log n → ∞.

**Claim (2):** Gaps are too small:
\[
a_{n+1} - a_n \approx \log\log n,\quad \log_2(a_{n+1}) \approx \log_2 n,
\]
so a_{n+1} - a_n - log_2(a_{n+1}) → -∞.

**Claim (3):** The weighted sum condition fails similarly.

**Conclusion:** floor(n log log n) is NOT covered. ∎

---

## 3. New Condition Needed

### Gap Analysis Summary

| Sequence | a_n/n → ∞ | Gap criterion | Status |
|----------|------------|--------------|--------|
| a_n = n^p (p>1) | ✓ | ✓ | **IRRATIONAL** (proved) |
| a_n = floor(n log n) | ✓ | ✗ | OPEN |
| a_n = floor(n log log n) | ✓ | ✗ | OPEN |

### What condition would close the gap?

To handle floor(n log n) and floor(n log log n), one needs a criterion weaker than:

\[
a_{n+1} - a_n - \log_2(a_{n+1}) \to \infty \quad\text{(Corollary 3.1)}
\]

**Candidate new condition (hypothesis):**

Perhaps a density-like condition on cumulative gaps:
\[
\sum_{k=1}^n \max(0, \log_2(a_{k+1}) - (a_{k+1} - a_k)) \to \infty?
\]

This would aggregate the "deficit" in each gap relative to log_2 and require the total deficit to diverge.

**Alternative approach:** Using the Kaneko-Suzuki-Tachiya framework more carefully:

The issue is that ∑_{a_n < x} a_n = O(x) fails. But perhaps one could prove irrationality using a lighter condition—a sublinear weighted sum along a sparse subsequence, not necessarily O(x) everywhere.

---

## 4. Lamport-Style Proof Summary

```
THEOREM 1: Polynomial irrationality
  HYPOTHESIS (1): a_n = n^p, p > 1
  HYPOTHESIS (2): a_n/n → ∞
  HYPOTHESIS (3): Gap criterion: limsup (a_{n+1}-a_n)/log_2(a_{n+1}) > 1
  CLAIM: ∑ a_n/2^{a_n} is irrational
    PROOF:
      STEP 1: Compute gap: a_{n+1}-a_n = pn^{p-1} + O(n^{p-2})
      STEP 2: Compute log: log_2(a_{n+1}) = p log_2 n + o(1)
      STEP 3: Ratio → ∞ > 1
      STEP 4: Apply Proposition 3 (log-gap criterion)
      QED

THEOREM 2: floor(n log n) analysis
  HYPOTHESIS: a_n = ⌊n log n⌋
  CLAIM (1): a_n/n → ∞ (proved)
  CLAIM (2): Gap criterion fails (proved)
  CLAIM (3): KST condition fails (proved)
  STATUS: OPEN
```

---

## 5. Results

### Polynomials Analyzed
- a_n = n^2, n^3, n^p for any p > 1

### Irrationality Status
- **a_n = n^p (p > 1): PROVABLY IRRATIONAL** via Corollary 3.1 (log-gap criterion)

### Near-Linear Cases
- **a_n = floor(n log n): OPEN** — gaps too small for current criteria
- **a_n = floor(n log log n): OPEN** — gaps even smaller

### New Condition Needed
To close the gap to these near-linear cases, one needs a criterion that captures accumulated gap "deficits" rather than requiring each individual gap to exceed log_2. The Kaneko-Suzuki-Tachiya weighted sum condition requires O(x), but perhaps a weaker sublinear variant along sparse subsequences could work.

---

## References

- Referee Enhancement Note (2026-04-14): Propositions 1-4
- Kaneko-Suzuki-Tachiya (2026): Sparse power series theorem
- Erdős Problem #260: Canonical statement