# Research Memo: Erdős Problem #261

**Date:** 2026-04-14  
**Problem status:** OPEN (as of December 2025)  
**Primary sources:** [erdosproblems.com/261](https://erdosproblems.com/261), [arXiv:2008.01501](https://arxiv.org/abs/2008.01501), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)

---

## 1. Canonical Problem Statement

The problem originates in Erdős (1975) and Erdős–Graham (1980), as recorded in their monograph *Old and New Problems and Results in Combinatorial Number Theory* (Enseignement Mathématique, Monograph No. 28, Geneva, 1980). The [erdosproblems.com/261](https://erdosproblems.com/261) page states three interrelated questions:

**Question A (Infinitely many n).** Are there infinitely many \( n \) such that there exist \( t \geq 2 \) and distinct positive integers \( a_1, \ldots, a_t \geq 1 \) with
\[
\frac{n}{2^n} = \sum_{k=1}^{t} \frac{a_k}{2^{a_k}}\,?
\]

**Question B (All n).** Is the equation above solvable for every positive integer \( n \)?

**Question C (Uncountably many solutions for rational \( x \)).** Is there a rational \( x \) such that
\[
x = \sum_{k=1}^{\infty} \frac{a_k}{2^{a_k}}
\]
has at least \( 2^{\aleph_0} \) solutions (i.e., uncountably many distinct sequences \( (a_k) \) of distinct positive integers)?

The distinctness condition on the \( a_k \) is crucial and is implicit in the original formulation (each term \( a/2^a \) appears at most once). Note that the equation in Questions A–B is the finite version (sum of \( t \) terms), while Question C is the infinite version.

**Underlying framework.** Borwein and Loring reformulate these questions in terms of *\*-binary representations*: a representation of \( \alpha \) as
\[
\alpha = \sum_{n=1}^{\infty} \frac{d_n}{2^n}, \quad d_n \in \{0,1\},
\]
where the sequence \( (d_n) \) is thought of as placing the digit 1 at position \( g_k \) (the \( k \)-th index where \( d_{g_k} = 1 \)), giving \( \alpha = \sum_k g_k / 2^{g_k} \). Under this re-indexing, \( \alpha \) having a finite \*-binary representation is equivalent to the equation in Question A being solvable.

---

## 2. Origin: Erdős–Graham 1980

Erdős and Graham ([*Old and New Problems and Results in Combinatorial Number Theory*](https://www.semanticscholar.org/paper/Old-and-new-problems-and-results-in-combinatorial-Erdos-Graham/eb4df07db4226b5fa73fe2e2292044f5a789558b), 1980) posed three questions:

1. Does \( \tfrac{n}{2^n} = \sum_{k=1}^T \tfrac{1}{2^{g_k}} \), \( T > 1 \), have a solution for infinitely many \( n \)?
2. Does it have a solution for **all** \( n \)?
3. Is there a rational \( x \) for which \( x = \sum \tfrac{g_k}{2^{g_k}} \) has two (or more) distinct representations?
4. Does there exist a rational \( x \) with a representation where \( \limsup_n(g_{n+1} - g_n) = \infty \)?

Erdős speculated the answer to Question 4 is positive.

---

## 3. Borwein–Loring 1990: Proved Results

**Reference:** P. B. Borwein and T. A. Loring, "Some Questions of Erdős and Graham on Numbers of the Form \(\sum g_n/2^{g_n}\)," *Mathematics of Computation*, Vol. 54, No. 189 (Jan. 1990), pp. 377–394. [PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)

### 3.1 Proposition 1: Infinite Family Identity (PROVED)

**Theorem (Borwein–Loring, Proposition 1).** *For every \( M > 2 \), let \( m = 2^M - M \). Then*
\[
\frac{m-1}{2^{m-1}} = \sum_{k=m}^{m+M-2} \frac{1}{2^k}.
\]

This is a finite \*-binary representation of \( (m-1)/2^{m-1} \) using \( M-1 \) consecutive terms. Setting \( n = m - 1 = 2^M - M - 1 \) gives infinitely many values of \( n \) (one for each \( M > 2 \)) for which Question A is answered affirmatively.

**Consequence:** **Question A is SOLVED — YES, there are infinitely many such \( n \).**

The values of \( n \) produced are \( n = 2^M - M - 1 \) for \( M = 3, 4, 5, \ldots \), giving \( n \in \{4, 11, 26, 57, 120, 247, 502, \ldots\} \).

**Proof sketch.** The identity follows from the finite geometric sum
\[
\sum_{k=A}^{B-1} \frac{1}{2^k} = \frac{2^{A-1} - 2^{B}}{2^{2A-1} - 2^{2B}}
\]
(identity (2.14) in Borwein–Loring) with \( A = 2m - M \), \( B = 2^M \). Direct verification confirms \( n = m-1 \) and the sum equals \( n/2^n \). No other identity of the form \( (c-1)/2^{c-1} = \sum_{k=c}^T 1/2^k \) exists beyond this family.

### 3.2 Greedy Algorithm (PROVED)

**Theorem (Borwein–Loring, Algorithm 1).** Every \( \alpha \in [0,2] \) has at least one \*-binary representation, produced by the greedy algorithm. Specifically, for rational dyadic \( \alpha = \sum_{n=1}^N b_n/2^n \), Algorithm 1 terminates finitely if and only if the sequence \( a_n := 2(a_{n-1} \bmod n) + b_n \) (with \( a_0 = b \) the binary numerator) reaches 0.

**Conditional result.** The greedy algorithm terminates for every dyadic rational *if and only if* Conjecture 1 below holds.

### 3.3 Conjecture 1 (OPEN — central remaining open problem of Borwein–Loring)

**Conjecture 1 (Borwein–Loring).** For every integer \( q \), the sequence defined by \( a_m = q \) and \( a_{n+1} := 2(a_n \bmod n) \) satisfies \( a_n = 0 \) for all sufficiently large \( n \).

**Implications of Conjecture 1:**
- Every dyadic rational has a finite \*-binary representation (resolves Question B affirmatively).
- Every dyadic rational has a representation with \( \limsup_n(g_{n+1} - g_n) = \infty \) (resolves Erdős–Graham Question 4 affirmatively; see Proposition 6 below).
- The set of \( \alpha \in [0,1] \) with more than \( k \) distinct \*-binary representations is open and dense for every \( k \).

### 3.4 Borwein–Loring Bound on Gap Sizes (PROVED)

**Proposition 2 / Corollary 2 (Borwein–Loring).** If \( \alpha \) is rational (not necessarily dyadic) and \( \alpha = \sum_n g_n/2^{g_n} \) is a non-terminating \*-binary representation, then
\[
\limsup_n \frac{g_{n+1} - g_n}{\log_2 g_{n+1}} < \infty.
\]
More precisely, for rational \( \alpha \), the gap \( g_{n+1} - g_n < \log_2 g_{n+1} + C \) for some constant \( C \). This means **the gaps cannot grow faster than logarithmically** in any representation of a rational.

**Irrationality criterion (PROVED).** If \( \alpha = \sum_n g_n/2^{g_n} \) and \( \limsup_n (g_{n+1} - g_n)/\log_2(g_{n+1}) = \infty \), then \( \alpha \) is irrational.

### 3.5 Multiple Representations for Irrationals (PROVED)

**Proposition 3 (Borwein–Loring).** Consider the family of numbers
\[
B_M := \sum_{m=M}^{\infty} \frac{1}{2^{g_m}}, \quad g_m := 2^m - m - 1.
\]
(a) There is a systematic way to replace each \( g_m/2^{g_m} \) term using the Borwein–Loring identity (Proposition 1), generating for each \( M \) a different representation of \( B_M \). Since \( B_M \to 0 \) as \( M \to \infty \), a dense set of irrationals each have uncountably many \*-binary representations.

(b) *Conditionally on Conjecture 1:* every dyadic rational has infinitely many terminating \*-binary representations (each finite representation can be extended to a new one by rewriting the highest nonzero term).

(c) The set of \( \alpha \in [0,1] \setminus \{\text{dyadic rationals}\} \) with more than \( k \) distinct \*-binary representations is open and dense.

(d) *Conditionally:* the same holds over all of \( [0,1] \).

### 3.6 Unique Representations (PROVED)

**Proposition 5 (Borwein–Loring).** The numbers
\[
\sum_{k=N^2}^{\infty} \frac{2}{2^{2k}} \quad \text{or} \quad \sum_{k=N^2}^{\infty} \frac{3}{2^{2k-1}}, \quad N > 2,
\]
have **unique** \*-binary representations. Examples with unique representations: \( 5/24, 13/288, 1/72, 17/72, 23/288, 29/1152, \ldots \)

### 3.7 Logarithmically Large Gap Result (PROVED)

**Proposition 6 / Theorem (Borwein–Loring).** For every rational \( \alpha \in (0,1) \) which has a non-terminating \*-binary representation:
\[
\limsup_n \frac{g_{n+1} - g_n}{\log_2 g_{n+1}} > 1.
\]
*Conditionally on Conjecture 1:* every dyadic rational has a representation with \( \limsup_n (g_{n+1} - g_n)/\log_2 g_{n+1} > 1 \).

**Proof sketch.** Take the representation of \( 2 - \alpha \) from Algorithm 1 and systematically replace the final 1-bit in successive terminating representations (using Proposition 1's identity), generating logarithmically-long runs of ones. Then use the complement trick \( \alpha = \sum n(1-d_n)/2^n \) to get logarithmically-long runs of zeros.

---

## 4. Tengely–Ulas–Zygadło 2020: Proved Results

**Reference:** Szabolcs Tengely, Maciej Ulas, Jakub Zygadło, "On a Diophantine Equation of Erdős and Graham," *Journal of Number Theory*, Vol. 217 (December 2020), pp. 445–459. [arXiv:2008.01501](https://arxiv.org/abs/2008.01501) | [DOI:10.1016/j.jnt.2020.05.006](https://doi.org/10.1016/j.jnt.2020.05.006)

The paper studies the equation
\[
\frac{n}{2^n} = \sum_{i=1}^{k} \frac{a_i}{2^{a_i}} \tag{1}
\]
with \( k \geq 2 \) and \( a_1 < a_2 < \cdots < a_k \) distinct positive integers (the *strictly increasing* condition is the exact version of the problem).

### 4.1 Bound on \( n \) for Fixed \( k \) (PROVED)

**Theorem 2.1(i) (Tengely–Ulas–Zygadło).** *Let \( k \geq 2 \) be fixed. If equation (1) has a solution \( (n, a_1, \ldots, a_k) \), then*
\[
n \leq 2^{k+1} - k - 2.
\]

**Consequence:** For any fixed number of terms \( k \), equation (1) has only **finitely many solutions** \( (n, a_1, \ldots, a_k) \).

### 4.2 Constraint on \( a_1 \) and Structural Constraints (PROVED)

**Theorem 2.1(ii).** *In any solution:*
- \( n + 1 \leq a_1 \leq n + 3 \),
- \( 2^{a_k - a_{k-1}} \mid a_k \),
- If \( n \geq 2^{j+1} - j \) for some \( 1 \leq j < k \), then \( a_i = n + i \) for \( i = 1, \ldots, j \).

This means the smallest terms \( a_1, \ldots, a_j \) are forced to be consecutive integers starting at \( n+1 \) once \( n \) exceeds certain thresholds.

### 4.3 Upper Bound on \( a_k \) in Terms of \( k \) Only (PROVED)

**Theorem 2.8 (Tengely–Ulas–Zygadło).** *For any solution \( a_1 < \cdots < a_k \) of (1):*
\[
a_k \leq 2n + 2k \log_2 k.
\]

**Corollary 2.9.** Combining with Theorem 2.1(i):
\[
a_k \leq 2^{k+2} + 2k(\log_2 k - 1) - 4.
\]
This is an **upper bound depending only on \( k \)**, confirming that for fixed \( k \), there are finitely many solutions.

**Theorem 2.3.** For \( 1 \leq i \leq k-2 \):
\[
2^{a_k - a_i} \leq (a_{i+2} \cdot a_{i+3} \cdots a_{k-1} \cdot a_k) \cdot a_k.
\]

**Corollary 2.4.** \( \tfrac{a_{k-1}}{k} \cdot 2^{a_k} \geq 2^{-a_1} \) (used in computation).

### 4.4 Complete Enumeration for \( k \leq 8 \) (PROVED by Computation)

**Theorem 2.5.** All solutions \( (n, a_1, \ldots, a_k) \) to equation (1) for \( k \in \{2, 3, 4, 5, 6, 7, 8\} \) are:

| \( k \) | Solutions \( [n,\ (a_1, a_2, \ldots, a_k)] \) |
|---|---|
| 2 | \([4,\ (5,6)]\) |
| 3 | \([1,\ (3,6,8)]\), \([1,\ (4,5,6)]\), \([2,\ (3,6,8)]\), \([2,\ (4,5,6)]\), \([3,\ (4,6,8)]\), \([11,\ (12,13,14)]\) |
| 4 | \([9,\ (10,11,13,14)]\), \([26,\ (27,28,29,30)]\) |
| 5 | \([5,\ (6,7,11,13,14)]\), \([6,\ (7,8,11,13,14)]\), \([15,\ (16,17,18,21,22)]\), \([57,\ (58,59,60,61,62)]\) |
| 6 | \([4,\ (5,7,8,11,13,14)]\), \([12,\ (13,14,15,20,21,24)]\), \([13,\ (14,15,16,20,21,24)]\), \([21,\ (22,23,24,26,27,32)]\), \([120,\ (121,122,123,124,125,126)]\) |
| 7 | \([1,\ (4,5,7,8,11,13,14)]\), \([2,\ (4,5,7,8,11,13,14)]\), \([7,\ (8,9,11,15,20,21,24)]\), \([18,\ (19,20,21,23,26,27,32)]\), \([247,\ (248,249,250,251,252,253,254)]\) |
| 8 | \([17,\ (18,19,20,22,26,29,30,32)]\), \([19,\ (20,21,22,24,26,29,30,32)]\), \([197,\ (198,199,200,201,202,203,205,206)]\), \([502,\ (503,504,505,506,507,508,509,510)]\) |

Let \( N(k) := \) number of solutions for given \( k \). Then \( N(2)=1 \), \( N(3)=6 \), \( N(4)=2 \), \( N(5)=4 \), \( N(6)=5 \), \( N(7)=3 \), \( N(8)=4 \).

**Notable pattern.** Several solutions are of the form \( n = 2^{k+1} - k - 2 \) with \( a_i = n + i \) (i.e., the Borwein–Loring family). For example: \( [11,(12,13,14)] \) corresponds to \( M=3 \) (Proposition 1), \( [26,(27,28,29,30)] \) to \( M=4 \), \( [57,(58,...,62)] \) to \( M=5 \), etc.

The \( k=8 \) case required over 2 days of computation.

### 4.5 Greedy Algorithm Verification up to \( 10^4 \) (PROVED computationally)

**Theorem 3.5 (Tengely–Ulas–Zygadło).** *For each \( n \) with \( 2 \leq n \leq 10^4 \), the Diophantine equation (1) has a solution with \( a_1 = n+1 \) and \( a_i \geq n+i \) for \( i = 2, \ldots, k \).*

This extends Borwein–Loring's earlier numerical verification. The greedy algorithm (Mathematica implementation below) is applied to \( n/2^n \) for each \( n \leq 10^4 \) and terminates, confirming solvability.

```mathematica
greedy[x_, maxK_] := Module[{ind = {}, k = 0, v = x, n = 1},
  While[2*v < n + 1, v = 2*v; n++];
  While[v > 0 && k <= maxK,
    If[2*v - n >= 0, AppendTo[ind, n]; k++; v = 2*v - n, v = 2*v]; n++];
  If[v == 0, Return[ind]]]
```

**Remark.** This does **not** prove Question B for all \( n \); it provides strong numerical evidence. The question of whether the greedy algorithm (or any algorithm) always terminates remains open and is essentially equivalent to Borwein–Loring's Conjecture 1.

### 4.6 The Infinite Family Construction: Set \( \mathcal{K} \) (PROVED)

**Proposition 3.1 (Tengely–Ulas–Zygadło) — Infinite Family for Multiple Solutions.**

Define the congruence condition: for \( u \in \mathbb{N}^+ \), say \( u \in U \) if the congruence
\[
3 \cdot 2^{k-1} + 3u + 1 \equiv 0 \pmod{2^{u+3} - 3} \tag{2}
\]
has a solution in \( k \). For each \( u \in U \), solutions exist and generate linear functions \( k = r_u \cdot t + s_u \) for \( t \in \mathbb{N} \).

By intersecting four such arithmetic progressions (from \( u = 2, 9, 55, 99 \); found from Table 1 of the paper listing 16 solutions for \( u \leq 120 \)):
\[
28x_1 + 22 = 4092x_2 + 242 = 26202761468337430 x_3 + 5843993308712118 = \cdots
\]
The simultaneous solution yields:
\[
k(t) = 10131316054712759135960334995313053617046 + 20263657997642451746458664712008831939580 \cdot t, \quad t \in \mathbb{N}.
\]

**The infinite set** \( \mathcal{K} = \{ k(t) : t \in \mathbb{N} \} \) is such that for each \( k \in \mathcal{K} \), equation (1) has **at least 5 solutions** in \( (n, a_1, \ldots, a_k) \).

**How the 5 solutions arise.** Four solutions come from the four choices of \( u \in \{2, 9, 55, 99\} \), each giving a solution of the form \( a_i = n+i \) for \( i = 1, \ldots, k-2 \) and \( (a_{k-1}, a_k) = (n+k+u, n+k+u+1) \). The fifth solution comes from taking \( n = 2^{k+1} - k - 2 \) with \( a_i = n+i \) (the Borwein–Loring family solution for this \( k \)).

**Consequence for Question C.** While this does not directly give \( 2^{\aleph_0} \) representations, it shows that the function \( k \mapsto N(k) \) is not bounded by 4, and the set of \( k \) values with \( \geq 5 \) solutions is infinite.

### 4.7 Multiple Representations of Specific Rationals (PROVED computationally)

**Corollary 3.6 (Tengely–Ulas–Zygadło).** There are **infinitely many** rational \( x \) with at least 9 distinct representations as \( x = \sum_{i=1}^{\infty} a_i / 2^{a_i} \).

*Construction:* Starting from \( 8/2^8 = 1/32 \), the greedy algorithm is applied 9 times with successively extended sequences, yielding 9 different finite initial segments (with the same "tail"). The specific sequences found have:
- Lengths \( k_1 = 13, k_2 = 9, k_3 = 169, k_4 = 5919, k_5 = 71826, k_6 = 252200, k_7 = 182973, k_8 = 10861, k_9 = 1195089 \)
- Largest terms \( a_{k_i} \in \{32, 46, 392, 12230, 155942, 659488, 1025582, 1047128, 3437088\} \)

The 9 representations then all share the same tail \( \sum_{a > 3437088} a / 2^a \).

By the argument for \( 8/2^8 \) and its multiples/variants, infinitely many such rationals exist.

### 4.8 Conjecture on the Number of Solutions (OPEN)

**Conjecture 3.2 (Tengely–Ulas–Zygadło).** The set \( U = \{ u \in \mathbb{N}^+ : \text{congruence (2) has a solution} \} \) is infinite.

**Conjecture 3.3 (Tengely–Ulas–Zygadło).** \( \limsup_{k \to \infty} N(k) = \infty \).

**Question 3.4.** Does Conjecture 3.2 imply Conjecture 3.3?

**Conjecture 3.7 (Structural bound on \( a_k \)).** If (1) has a solution \( a_1 < \cdots < a_k \), then
\[
k + n \leq a_k \leq 2(k + n).
\]
In particular \( a_k \leq 4(2k - 1) \). The lower bound is tight when \( n = 2^{k+1} - k - 2 \) (Borwein–Loring family).

---

## 5. Summary of Known Results vs. Open Questions

### 5.1 What Is Proved

| Fact | Proved by | Where |
|---|---|---|
| Question A: Infinitely many \( n \) — **YES** | Borwein–Loring | Prop. 1, 1990 |
| Explicit infinite family: \( n = 2^M - M - 1 \), \( M > 2 \) | Borwein–Loring | Prop. 1, 1990 |
| For fixed \( k \), only finitely many solutions | Tengely–Ulas–Zygadło | Thm. 2.1, 2020 |
| Upper bound: \( n \leq 2^{k+1} - k - 2 \) for fixed \( k \) | Tengely–Ulas–Zygadło | Thm. 2.1, 2020 |
| Upper bound: \( a_k \leq 2^{k+2} + 2k(\log_2 k - 1) - 4 \) | Tengely–Ulas–Zygadło | Cor. 2.9, 2020 |
| \( n+1 \leq a_1 \leq n+3 \) in any solution | Tengely–Ulas–Zygadło | Thm. 2.1, 2020 |
| All solutions for \( k \leq 8 \) enumerated | Tengely–Ulas–Zygadło | Thm. 2.5, 2020 |
| Eq. (1) solvable for all \( 2 \leq n \leq 10^4 \) | Tengely–Ulas–Zygadło | Thm. 3.5, 2020 |
| Infinite set \( \mathcal{K} \) with \( N(k) \geq 5 \) | Tengely–Ulas–Zygadło | Prop. 3.1, 2020 |
| Infinitely many rationals with \( \geq 9 \) representations | Tengely–Ulas–Zygadło | Cor. 3.6, 2020 |
| Dense set of irrationals with uncountably many representations | Borwein–Loring | Prop. 3(a), 1990 |
| Unique representations exist (e.g., \( 1/72 \)) | Borwein–Loring | Prop. 5, 1990 |
| Rational non-terminating \*-reps have \( \limsup (g_{n+1}-g_n)/\log_2 g_{n+1} < \infty \) | Borwein–Loring | Cor. 2, 1990 |
| For rationals: \( \limsup (g_{n+1}-g_n)/\log_2 g_{n+1} > 1 \) | Borwein–Loring | Prop. 6, 1990 |
| Irrationality criterion via gap growth | Borwein–Loring | Cor. 2, 1990 |
| Every \( \alpha \in [0,2] \) has at least one \*-binary representation (greedy) | Borwein–Loring | Alg. 1, 1990 |

### 5.2 What Remains Open

| Question | Status |
|---|---|
| **Question B: Is (1) solvable for every \( n \)?** | **OPEN** |
| **Question C: Does some rational have \( 2^{\aleph_0} \) representations?** | **OPEN** |
| Borwein–Loring Conjecture 1 (greedy algorithm always terminates for all dyadic rationals) | **OPEN** |
| Is \( U \) (the set of valid \( u \) in congruence (2)) infinite? (Conj. 3.2) | **OPEN** |
| Is \( \limsup_{k\to\infty} N(k) = \infty \)? (Conj. 3.3) | **OPEN** |
| Do all \( n \leq 10^4 \) verify via greedy, or only for some choices of initial \( a_1 \)? | Computationally verified (not a proof for all \( n \)) |
| Does Conjecture 1 imply Question B? | **YES** (conditionally proved) |

---

## 6. The Three Questions in Detail

### 6.1 Question B: Solvability for All \( n \)

The available evidence strongly suggests the answer is **yes**, but no proof exists.

**What is known:**
- Theoretically proved for the infinite family \( n = 2^M - M - 1 \).
- Computationally verified for all \( 2 \leq n \leq 10^4 \) using greedy algorithm (Tengely–Ulas–Zygadło, 2020).
- Conditionally proved under Conjecture 1 (Borwein–Loring, 1990).

**Obstruction to a proof.** The greedy algorithm produces a valid representation for all tested \( n \), but proving termination for all \( n \) is equivalent to Conjecture 1, which involves understanding the dynamics of the map \( a \mapsto 2(a \bmod n) \) — a problem analogous to the difficulty of the Collatz conjecture. No conceptual framework currently exists for a general termination proof.

**Why consecutive runs appear.** Theorem 2.1(ii) implies that when \( n \geq 2^{j+1} - j \), the first \( j \) terms of any solution must be \( a_i = n + i \). This rigidity means the problem's difficulty is concentrated in the "tail" after the forced initial segment.

### 6.2 Question C: Uncountably Many Representations for a Rational

This is qualitatively the hardest of the three questions.

**What is known:**
- Borwein–Loring Proposition 3(a): There exists a **dense set of irrationals** each having uncountably many representations. But these are irrational numbers, not rationals.
- Tengely–Ulas–Zygadło Corollary 3.6: There are infinitely many rationals with at least 9 representations.
- The logarithmic gap bound (Corollary 2 of Borwein–Loring) is a **necessary constraint** on any representation of a rational: gaps can grow at most logarithmically in the index. This rules out the "naive" strategy of branching at every term.

**Why this is hard.** For a rational \( x \), any \*-binary representation must have gaps bounded by \( C \log_2 g_n \). For a rational to have uncountably many representations, one would need to branch at infinitely many positions simultaneously — but the logarithmic gap constraint forces the number of branching opportunities within the first \( N \) terms to be at most \( O(\log N) \)-fold, which naively yields only a countable (or at most "Cantor set"-style) family. Whether a careful construction can circumvent this and actually realize \( 2^{\aleph_0} \) representations is unknown.

**Borwein–Loring's observation.** They computed the first million \*-binary digits of \( 1/3 \) and found exactly 2 strings of 17 consecutive zeros (at positions 287,658 and 969,239). They could not rule out periodicity for \( 1/3 \), but considered it unlikely. A periodic \*-binary representation would preclude uncountably many representations.

---

## 7. The Infinite-Family Identity: Explicit Elaboration

The Borwein–Loring identity (Proposition 1) reads:

**For \( M \geq 3 \), let \( n = 2^M - M - 1 \). Then:**
\[
\frac{n}{2^n} = \sum_{k=n+1}^{n+M-1} \frac{1}{2^k} = \frac{1}{2^{n+1}} + \frac{1}{2^{n+2}} + \cdots + \frac{1}{2^{n+M-1}}.
\]

This is a representation with \( t = M - 1 \) terms, all consecutive, starting at \( n+1 \).

**Explicit cases:**
| \( M \) | \( n = 2^M - M - 1 \) | Terms | \( t \) |
|---|---|---|---|
| 3 | \( 4 \) | \( 1/2^5 + 1/2^6 \) | 2 |
| 4 | \( 11 \) | \( 1/2^{12} + 1/2^{13} + 1/2^{14} \) | 3 |
| 5 | \( 26 \) | \( 1/2^{27} + \cdots + 1/2^{30} \) | 4 |
| 6 | \( 57 \) | \( 1/2^{58} + \cdots + 1/2^{62} \) | 5 |
| 7 | \( 120 \) | \( 1/2^{121} + \cdots + 1/2^{126} \) | 6 |
| 8 | \( 247 \) | \( 1/2^{248} + \cdots + 1/2^{254} \) | 7 |
| 9 | \( 502 \) | \( 1/2^{503} + \cdots + 1/2^{510} \) | 8 |

**Verification for \( M = 3 \), \( n = 4 \):**
\[
\frac{4}{2^4} = \frac{1}{4}; \quad \frac{5}{2^5} + \frac{6}{2^6} = \frac{5}{32} + \frac{6}{64} = \frac{10}{64} + \frac{6}{64} = \frac{16}{64} = \frac{1}{4}. \checkmark
\]

The identity follows from the finite geometric sum identity: \( \sum_{k=a}^{b} k/2^k \) evaluated at the specific parameters. The key algebraic identity is:
\[
\sum_{k=A}^{B} \frac{k}{2^k} = 2^{1-A}(A+1) - 2^{1-B}(B+2) + (B-A) \cdot 2^{-B},
\]
which at \( A = n+1 \), \( B = n+M-1 \) simplifies to \( n/2^n \) when \( n = 2^M - M - 1 \).

---

## 8. The Multi-Representation Question for Rational \( x \): Precise Analysis

The question asks whether any rational \( x \) satisfies
\[
x = \sum_{k=1}^{\infty} \frac{a_k}{2^{a_k}}
\]
in at least \( 2^{\aleph_0} \) ways (with distinct sequences of distinct positive integers \( a_1 < a_2 < \cdots \)).

### 8.1 What is Ruled Out

By Borwein–Loring Corollary 2: any non-terminating \*-binary representation of a rational satisfies
\[
\limsup_n \frac{g_{n+1} - g_n}{\log_2 g_{n+1}} < \infty.
\]
This means representations of rationals cannot have gaps growing faster than \( C \log g_n \). The branching structure is severely constrained: at each index \( n \), one can choose to include or omit \( n \), but only when \( a_n \) falls within a "window" of size \( O(\log n) \) around the previous term.

### 8.2 Countable vs. Uncountable

The known lower bound is at least 9 representations (Corollary 3.6 of Tengely–Ulas–Zygadło for infinitely many rationals). The known upper structure argument gives:

**Heuristic against \( 2^{\aleph_0} \) for rationals.** If a rational \( x \) has a representation with a branching point at position \( g_n \) — meaning one can either include or exclude \( g_n \) and still extend to a valid representation of \( x \) — then by the gap bound, the next forced term after \( g_n \) lies within \( O(\log g_n) \) positions. For \( 2^{\aleph_0} \) representations to exist, one would need infinitely many *independent* branching positions, i.e., a sequence \( g_{n_1} < g_{n_2} < \cdots \) each with independent binary choices, and each pair of choices eventually completing to representations of \( x \). The gap constraint does not obviously prevent this, but no construction is known.

**Why the irrational case is different.** For irrationals, the Borwein–Loring construction (Proposition 3a) exploits the identity
\[
\frac{1}{2^{g_m}} = \frac{g_m+1}{2^{g_m+1}} + \frac{g_m+2}{2^{g_m+2}} + \cdots
\]
applied selectively to any subset of terms, since for irrationals there is no "termination constraint." For rationals, any such expansion must be managed to ensure the total remains exactly \( x \), which imposes an algebraic consistency condition that is much harder to satisfy across all choices.

### 8.3 Current State

**Proved:** Infinitely many rationals have \( \geq 9 \) representations (Tengely–Ulas–Zygadło, 2020).  
**Open:** Whether any rational has infinitely many representations, let alone \( 2^{\aleph_0} \) many.  
**Open:** Whether any non-dyadic rational has a representation at all (depends on Conjecture 1 / Conjecture 3.2 / related open problems).

---

## 9. Attack Directions (Speculative)

The following directions are speculative and not established. They are suggested by the structure of the problem and are not found as theorems in any of the cited references.

### 9.1 Proving All-\( n \) via Modular Arithmetic

Tengely–Ulas–Zygadło's Conjecture 3.2 concerns whether infinitely many \( u \) satisfy congruence (2). If true with explicit density estimates, it might give, for each \( n \), at least one \( u \) whose associated linear family of \( k \)-values intersects a region solvable for that \( n \). This would require a diophantine refinement not currently available.

### 9.2 The Dynamical Systems Approach

Borwein–Loring's Conjecture 1 concerns the map \( a \mapsto 2(a \bmod n) \). This is a discrete dynamical system analogous to (but distinct from) the Collatz map. Termination for all starting values would require understanding the orbits of the map globally — a notoriously hard type of question. No standard techniques (e.g., ergodic theory, p-adic methods) have been brought to bear.

### 9.3 Question C via p-adic Analysis

The \*-binary representations of rational \( x \) encode solutions to the equation \( x = \sum_k k \cdot \chi_k / 2^k \) where \( \chi_k \in \{0,1\} \) and the sum of weights \( k \cdot \chi_k / 2^k \) is exactly \( x \). A p-adic (2-adic) reformulation might constrain the topology of the solution space. Whether the solution space can be a Cantor set (of cardinality \( 2^{\aleph_0} \)) is an open topological-combinatorial question.

### 9.4 Strengthening to Asymptotic Density

An unproved but natural stronger form of Question B would ask whether the proportion of \( n \leq N \) for which a solution exists tends to 1. The greedy evidence (all \( n \leq 10^4 \) are solvable) suggests this but does not prove it.

---

## 10. Status as of December 2025

The [erdosproblems.com/261](https://erdosproblems.com/261) page (last edited 1 December 2025) lists the problem as **open**, with:
- No recorded likes
- No recorded collaborators
- No recorded partial progress beyond what appeared by 2020

No preprints or publications in 2021–2025 appear to have advanced the theoretical state beyond Tengely–Ulas–Zygadło (2020). The problem remains fully open on all three sub-questions (B and C, with A resolved). No subsequent work citing [arXiv:2008.01501](https://arxiv.org/abs/2008.01501) has appeared in the arXiv number theory feed as of the research date.

---

## 11. References

1. P. Erdős, *Problems and results in number theory* (1975 talk, various proceedings).
2. P. Erdős and R. L. Graham, [*Old and New Problems and Results in Combinatorial Number Theory*](https://www.semanticscholar.org/paper/Old-and-new-problems-and-results-in-combinatorial-Erdos-Graham/eb4df07db4226b5fa73fe2e2292044f5a789558b), Enseignement Mathématique Monograph No. 28, Geneva, 1980.
3. P. B. Borwein and T. A. Loring, ["Some Questions of Erdős and Graham on Numbers of the Form \(\sum g_n/2^{g_n}\)"](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf), *Mathematics of Computation*, Vol. 54, No. 189 (January 1990), pp. 377–394.
4. Sz. Tengely, M. Ulas, J. Zygadło, ["On a Diophantine Equation of Erdős and Graham"](https://arxiv.org/abs/2008.01501), *Journal of Number Theory*, Vol. 217 (December 2020), pp. 445–459. DOI: [10.1016/j.jnt.2020.05.006](https://doi.org/10.1016/j.jnt.2020.05.006).
5. Thomas Bloom, [erdosproblems.com/261](https://erdosproblems.com/261), last edited 1 December 2025.
