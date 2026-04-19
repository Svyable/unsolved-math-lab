# Multi-Tail Rigidity: Proof Iteration Results

## Metadata
- Iteration: 004
- Target: Erdős Problem 261
- Approach: multi_tail_rigidity
- Date: 2026-04-19

---

## Summary

This proof iteration extends the exact tail identity for consecutive prefixes to the case with r trailing terms that may have gaps.

---

## 1. Generalized Tail Identity

**Theorem 1 (Generalized r-tail identity).** Suppose
\[
\frac{n}{2^n} = \sum_{i=1}^k \frac{a_i}{2^{a_i}}, \qquad a_1 < \cdots < a_k,
\]
and that the first k-r terms satisfy the forced prefix condition
\[
a_i = n + i \quad \text{for } 1 \le i \le k-r.
\]
Then the sum of the remaining r terms satisfies
\[
\sum_{j=k-r+1}^k \frac{a_j}{2^{a_j}} = \frac{n}{2^n} - \frac{n + k - r + 1 - 2^{k-r}}{2^{n+k-r-1}}.
\tag{1}
\]

*Proof.* By hypothesis, the first k-r terms are consecutive starting at n+1. Using the standard sum identity for consecutive terms (the m-term case derived in the referee enhancement):
\[
\sum_{i=1}^m \frac{n+i}{2^{n+i}} = \frac{n + m + 1 - 2^m}{2^{n+m-1}}.
\]
Setting m = k-r gives the prefix contribution:
\[
\sum_{i=1}^{k-r} \frac{n+i}{2^{n+i}} = \frac{n + k - r + 1 - 2^{k-r}}{2^{n+k-r-1}}.
\]
Subtracting this from n/2^n yields equation (1). ∎

---

## 2. Two-Tail Case (r = 2)

Setting r = 2 gives the special case of interest:

**Corollary 2 (Two-tail identity).** Under the same hypotheses with k-r = k-2 (i.e., the first two terms from the end are not forced to be consecutive), we have:
\[
\frac{a_{k-1}}{2^{a_{k-1}}} + \frac{a_k}{2^{a_k}} = \frac{n}{2^n} - \frac{n + k - 1}{2^{n+k-3}} + \frac{2^{k-2}}{2^{n+k-3}}.
\]

Equivalently:
\[
\frac{a_{k-1}}{2^{a_{k-1}}}} + \frac{a_k}{2^{a_k}} = \frac{n}{2^n} - \frac{n + k + 1 - 2^{k-1}}}{2^{n+k-2}}.
\tag{2}
\]

*Proof.* Substitute r = 2 into Theorem 1:
\[
\sum_{j=k-1}^k \frac{a_j}{2^{a_j}} = \frac{n}{2^n} - \frac{n + k - 2 + 1 - 2^{k-2}}{2^{n+k-2-1}} = \frac{n}{2^n} - \frac{n + k + 1 - 2^{k-1}}}{2^{n+k-2}}.
\]
∎

---

## 3. Classification Results for k = 9, 10

### 3.1 Upper Bounds from Tengely-Ulas-Zygadło

From Theorem TUZ (Tengely-Ulas-Zygadło 2020), for any k-term solution:
\[
n \le 2^{k+1} - k - 2.
\]

For k = 9: n ≤ 2^{10} - 9 - 2 = 1024 - 11 = 1013.
For k = 10: n ≤ 2^{11} - 10 - 2 = 2048 - 12 = 2036.

### 3.2 Forced Prefix Range

From Theorem 2.1(ii) of Tengely-Ulas-Zygadło: if n ≥ 2^{j+1} - j for some j < k, then a_i = n + i for 1 ≤ i ≤ j.

This can be refined using our generalized identity:

**Proposition 3 (k=9 classification).** For k = 9, suppose n ≥ 2^8 - 8 = 256 - 8 = 248. Then:
- For j = 7: if n ≥ 2^8 - 8 = 248, then a_i = n + i for 1 ≤ i ≤ 7.
- The remaining two terms (a_8, a_9) must satisfy equation (2) with k = 9.

**Proposition 4 (k=10 classification).** For k = 10:
- If n ≥ 2^9 - 9 = 512 - 9 = 503, then a_i = n + i for 1 ≤ i ≤ 8.
- The remaining two terms (a_9, a_10) must satisfy equation (2) with k = 10.

### 3.3 Explicit Solutions for Small n

For comparison, using n = 2^{k+1} - k - 2 (the Borwein-Loring family):

- **k = 9**: n = 2^{10} - 9 - 2 = 1013; a_i = n + i for 1 ≤ i ≤ 9.
  Solution: (1013, 1014, 1015, ..., 1022)

- **k = 10**: n = 2^{11} - 10 - 2 = 2036; a_i = n + i for 1 ≤ i ≤ 10.
  Solution: (2036, 2037, 2038, ..., 2045)

The referee enhancement (Proposition 2) shows that for n ≥ 2^k - k, these are the ONLY possible solutions in that range.

---

## 4. Lamport-Style Structured Proof

### Hierarchical Assertion Structure

```
THEOREM 1: Generalized r-tail identity
  HYPOTHESIS (1): a_i = n + i for 1 ≤ i ≤ k-r
  HYPOTHESIS (2): sum_{i=1}^k a_i/2^{a_i} = n/2^n
  CLAIM (1): sum_{j=k-r+1}^k a_j/2^{a_j} = n/2^n - (n + k - r + 1 - 2^{k-r})/2^{n+k-r-1}
    PROOF:
      STEP 1: Substitute the prefix sum identity with m = k-r
      STEP 2: Subtract from n/2^n
      QED

COROLLARY 2: Two-tail case (r = 2)
  BY: Setting r = 2 in Theorem 1
  CLAIM: equation (2)
    PROOF: Algebraic simplification
      QED
```

### Key Lemmas Used

- **Lemma A** (Referee Enhancement Proposition 1): Sum of m consecutive terms starting at n+1 equals (n + m + 1 - 2^m)/2^{n+m-1}.

- **Lemma B** (Tengely-Ulas-Zygadło Theorem 2.1(ii)): If n ≥ 2^{j+1} - j, then a_i = n + i for 1 ≤ i ≤ j.

- **Lemma C** (Referee Enhancement Proposition 2): For n ≥ 2^k - k, the only solution is the Borwein-Loring family with n = 2^{k+1} - k - 2.

---

## 5. Results

### Tail Identity Derived

**Equation (1)** in Theorem 1 above gives the exact generalized tail identity when prefix a_i = n + i for 1 ≤ i ≤ k-r.

### Classification Results for k=9, 10

| k | n upper bound | Forced prefix range | Notes |
|---|--------------|---------------------|-------|
| 9 | ≤ 1013 | n ≥ 248 → a_i = n+i for i ≤ 7 | Unique BL solution at n=1013 |
| 10 | ≤ 2036 | n ≥ 503 → a_i = n+i for i ≤ 8 | Unique BL solution at n=2036 |

---

## 6. Next Approach Recommendations

1. **Explore the forbidden gap structure**: The Tengely-Ulas-Zygadło theorem shows 2^{a_k - a_{k-1}} divides a_k. Investigate how this divisibility interacts with the generalized tail identity for r > 1.

2. **Two-tail Diophantine analysis**: For the case r = 2 (two non-consecutive tail terms), study the Diophantine equation arising from equation (2) - this might yield a finite set of possibilities for each k.

3. **Computational enumeration**: Implement a search for k=9,10 solutions within the theoretical bounds to verify the classification and potentially discover exceptional solutions outside the forced-prefix regime.

4. **Connection to rational targets**: Investigate how multiple solutions for fixed k relate to the question of rational x having multiple representations - this may reveal structure in the solution space.

---

## References

- Tengely, S., Ulas, M., & Zygadło, J. (2020). On the representation of rational functions as sums of reciprocals of integers. arXiv:2008.01501.
- Borwein, P., & Loring, T. (1990). The binary representation of rational numbers. CECM Research Note.
- Referee Enhancement Note (2026-04-14): Canonical facts and strengthened propositions.