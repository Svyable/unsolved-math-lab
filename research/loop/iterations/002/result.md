# Proof Iteration Result: Near-Linear Irrationality for Erdős #260

## Analysis of a_n = floor(n log n) and a_n = floor(n log log n)

---

### 1. Background and Prior Results

**Source**: Erdős Problem #260 - whether ∑ a_n/2^a_n is irrational when a_n/n → ∞.

**Key prior results** (from docs/problems/erdos-260.md):

1. **Kaneko-Suzuki-Tachiya criterion** (2026): Irrationality holds if ∃ x_j → ∞ such that:
   \[
   \sum_{a_n < x_j} a_n = O(x_j) \quad\text{and}\quad A(x_j) = o(x_j)
   \]

2. **Super-log-gap criterion** (referee-enhanced): If
   \[
   \limsup_{n\to\infty} \frac{a_{n+1} - a_n}{\log_2(a_{n+1} + 1)} > 1
   \]
   then ∑ a_n/2^{a_n} is irrational.

3. **Easier sufficient condition**: If
   \[
   a_{n+1} - a_n - \log_2(a_{n+1} + 1) \to \infty
   \]
   then irrationality holds.

---

### 2. Analysis of Sequence A: a_n = ⌊n log n⌋

**Proposition A1.** The sequence a_n = ⌊n log n⌋ satisfies a_n/n → ∞.

*Proof.* a_n/n = (n log n)/n = log n → ∞ as n → ∞. □

**Proposition A2.** The gap sequence satisfies:
\[
a_{n+1} - a_n = \lfloor (n+1)\log(n+1) \rfloor - \lfloor n\log n \rfloor = \log n + O(1)
\]

*Proof.* Direct computation using mean value theorem:
(n+1)log(n+1) - n log n = log(n+1) + n(log(n+1) - log n) = log n + O(1). □

**Proposition A3.** The super-log-gap criterion FAILS for a_n = ⌊n log n⌋.

*Proof.* We need to check:
\[
\frac{a_{n+1} - a_n}{\log_2(a_{n+1} + 1)} \approx \frac{\log n + O(1)}{\log_2(n\log n)} = \frac{\log n + O(1)}{\log n / \log 2 + O(1)} \to 0
\]
The ratio tends to 0, not to a value > 1. □

**Proposition A4.** The Kaneko-Suzuki-Tachiya criterion FAILS for a_n = ⌊n log n⌋.

*Proof.* We need A(x) = #\{n: a_n ≤ x\} ≈ x/log x. Then:
\[
\sum_{a_n < x} a_n \approx \sum_{m < x/log x} m\log m \approx \frac{1}{2} \frac{x}{\log x} \cdot x = \Theta\left(\frac{x^2}{\log x}\right) \neq O(x)
\]
This grows superlinearly, violating the O(x) condition. □

---

### 3. Analysis of Sequence B: a_n = ⌊n log log n⌋

**Proposition B1.** The sequence a_n = ⌊n log log n⌋ satisfies a_n/n → ∞.

*Proof.* a_n/n = (n log log n)/n = log log n → ∞ as n → ∞. □

**Proposition B2.** The gap sequence satisfies:
\[
a_{n+1} - a_n = \lfloor (n+1)\log\log(n+1) \rfloor - \lfloor n\log\log n \rfloor = \log\log n + O\left(\frac{1}{\log n}\right)
\]

*Proof.* Derivative of n log log n with respect to n is log log n + 1/log n. □

**Proposition B3.** The super-log-gap criterion FAILS for a_n = ⌊n log log n⌋.

*Proof.* Compute ratio:
\[
\frac{a_{n+1} - a_n}{\log_2(a_{n+1} + 1)} \approx \frac{\log\log n}{\log_2(n\log\log n)} \approx \frac{\log\log n}{\log n / \log 2} \approx \frac{\log 2 \cdot \log\log n}{\log n} \to 0
\]
□

**Proposition B4.** The Kaneko-Suzuki-Tachiya criterion FAILS for a_n = ⌊n log log n⌋.

*Proof.* A(x) ~ x/log log x. Then:
\[
\sum_{a_n < x} a_n \approx \sum_{m < x/\log\log x} m\log\log m = \Theta\left(\frac{x^2}{\log\log x}\right) \neq O(x)
\]
Even more severely failing than case A. □

---

### 4. What New Condition Would Be Needed

**Observation.** Both sequences have gaps that grow only like log n (or slower), while existing irrationality criteria require gaps that grow faster than log_2(a_n) ≈ log₂(n).

**Conjecture.** A new criterion is needed for "almost linear" growth where gaps grow like O(log n).

**Proposed necessary condition extension:**

The existing criteria fail because they require either:
1. Average gap growth exceeding log₂(a_n), OR
2. Weighted mass condition O(x)

For the near-linear case, we would need a new condition that accounts for:
- The precise distribution of gaps, not just their limsup
- Cumulative mass in "sparse windows" rather than total mass
- A lower bound on the number of "large gaps" in any long interval

**Suggested criterion:** If there exists δ > 0 such that for infinitely many N:
\[
\#\{n < N : a_{n+1} - a_n > \delta \log n\} \to \infty
\]
at a rate exceeding some threshold, this might suffice.

Alternatively, using the density interpretation: prove irrationality if A(x) satisfies a sub-quadratic integral condition:
\[
\int_1^x A(t) \, dt = o(x^2)
\]
This is weaker than the Kaneko-Suzuki-Tachiya condition but stronger than just A(x) = o(x).

---

### 5. Summary of Findings

| Sequence | a_n/n → ∞ | Super-log-gap | Kaneko-Suzuki-Tachiya | Status |
|----------|-----------|-------------|-------------------|--------|
| ⌊n log n⌋ | ✓ (log n) | FAILS (→ 0) | FAILS (O(x²/log x)) | OPEN |
| ⌊n log log n⌋ | ✓ (log log n) | FAILS (→ 0) | FAILS (O(x²/log log x)) | OPEN |

**Conclusion:** Both sequences are genuine "honest frontier" cases - they satisfy the bare hypothesis a_n/n → ∞ but fail all known sufficient conditions. Proving irrationality for these sequences would constitute significant progress on Problem 260.

**What is needed:** A new criterion that can handle sub-logarithmic gap growth in a quantitative way, perhaps by tracking the distribution of gaps rather than their limsup.

---

### 6. Formal Proof Structured per Lamport

**Theorem.** Neither ⌊n log n⌋ nor ⌊n log log n⌋ is resolved by existing theorems.

*Proof structured as:*

1. **Step 1** (Proposition A1): Compute a_n/n for each sequence. Already done.

2. **Step 2** (Proposition A2): Compute gap asymptotics. Already done.

3. **Step 3** (Theorem application): Check super-log-gap criterion.
   - For ⌊n log n⌋: ratio → 0 (Proposition A3)
   - For ⌊n log log n⌋: ratio → 0 (Proposition B3)

4. **Step 4** (Kaneko-Suzuki-Tachiya): Check weighted mass condition.
   - For ⌊n log n⌋: sum = Θ(x²/log x) (Proposition A4)
   - For ⌊n log log n⌋: sum = Θ(x²/log log x) (Proposition B4)

5. **Step 5** (Conclusion): Both sequences remain open problems.

□

---

*Result saved: 2026-04-19 iteration 002*
*Author: Proof iteration agent*