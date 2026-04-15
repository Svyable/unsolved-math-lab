# Research Memo: Erdős Problem #260
**Date:** 2026-04-14  
**Status:** OPEN (as of February 2026)  
**Canonical statement:** Let \(a_1 < a_2 < \cdots\) be a strictly increasing sequence of positive integers such that \(a_n/n \to \infty\). Is \(\displaystyle\sum_{n=1}^{\infty} \frac{a_n}{2^{a_n}}\) necessarily irrational?

---

## 1. Problem Statement and Context

### Canonical formulation

Let \((a_n)_{n \geq 1}\) be a strictly increasing sequence of positive integers satisfying
\[
\frac{a_n}{n} \to \infty \quad (n \to \infty).
\]
Must the sum
\[
S = \sum_{n=1}^{\infty} \frac{a_n}{2^{a_n}}
\]
be irrational?

The series converges absolutely for any such sequence because \(a_n \to \infty\) implies \(a_n/2^{a_n} \to 0\) exponentially fast. The hypothesis \(a_n/n \to \infty\) is equivalent to saying the sequence has **zero natural density**: the counting function \(A(x) = \#\{n : a_n \leq x\} = o(x)\) as \(x \to \infty\).

### Source record

The problem appears at [erdosproblems.com #260](https://www.erdosproblems.com/260) (last edited 1 February 2026), with references:
- [Er74b] — Erdős, 1974  
- [ErGr80] — Erdős and Graham, *Old and New Problems and Results in Combinatorial Number Theory*, 1980  
- [Er81h] / [Er81l] — Erdős, *Sur l'irrationalité d'une certaine série*, C. R. Acad. Sci. Paris Sér. I Math. **292** (1981), 765–768  
- [Er88c] — Erdős, *On the irrationality of certain series: problems and results*, 1988 (available at [renyi.hu](https://www.renyi.hu/~p_erdos/1988-22.pdf))  
- [Va99] — *Some of Paul's Favorite Problems* (1999 Budapest conference booklet)

The problem also appears (with the slightly different formulation \(a_{n+1} - a_n \to \infty\)) in the 1999 booklet [Va99, 1.33]; that variant was already settled by Erdős in 1981.

---

## 2. Proved Results (Established Facts)

### 2.1 Erdős's 1981 theorem (two sufficient conditions)

Erdős ([Er81l]) proved that \(S\) is irrational under either of the following **stronger** hypotheses:

**(A) Diverging gaps:** \(a_{n+1} - a_n \to \infty\).

**(B) Super-linear density:**
\[
a_n \gg n\sqrt{\log n \, \log\log n}.
\]

**Important:** Condition (A) strictly implies \(a_n/n \to \infty\) (by a simple argument), so it is a stronger assumption. Condition (B) also implies \(a_n/n \to \infty\) and is strictly stronger as well. **Neither** condition is equivalent to the hypothesis \(a_n/n \to \infty\) stated in Problem #260.

The proof of the 1981 result is described in [Er88c, p. 103–104] as "not entirely trivial." It relies on an integrality/contradiction argument: assuming \(S = p/q\), multiply through by \(2^{a_N}\) and examine the resulting integer expression, exploiting gap conditions or density conditions to show the remainder term is sandwiched strictly between consecutive integers.

**Proof sketch (condition A):** If gaps diverge, one can find indices where the contribution of a single term \(a_N / 2^{a_N}\) is the dominant fractional part; the gap condition ensures that \(2^{a_{N+1}} / 2^{a_N} \to \infty\), so the tail series after truncation at \(N\) is negligibly small compared to a rational approximation gap. The integrality contradiction follows from the next term being large relative to the tail.

**Proof sketch (condition B):** The count \(A(x) \leq C x / \sqrt{\log x \log\log x}\) provides a density estimate permitting a pigeonhole argument on the fractional parts \(\{a_n / q\}\) for a hypothetical rational denominator \(q\).

### 2.2 Simple sufficient condition via exponential sparseness

A standard folk result (see [Er88c, p. 103]) states: if
\[
\lim_{k \to \infty} a_k^{1/2^k} = \infty,
\]
i.e., if the sequence grows faster than \(c^{2^k}\) for every \(c > 0\), then \(\sum 1/2^{a_k}\) is irrational. By comparison (adding the polynomial weight \(a_n\) changes things quantitatively but not qualitatively in the doubly-exponential regime), the sum \(\sum a_n / 2^{a_n}\) is also irrational in this range. **This is far stronger than \(a_n/n \to \infty\).**

### 2.3 An equivalent restatement

Write \(S = \sum_n a_n / 2^{a_n}\). One may expand this as a binary series. Define the indicator function \(\mathbf{1}_A(k) = 1\) if \(k \in \{a_n\}\), zero otherwise. Then
\[
S = \sum_{k=0}^{\infty} \frac{k \cdot \mathbf{1}_A(k)}{2^k},
\]
which is a weighted version of the generating function of \(A = \{a_1, a_2, \ldots\}\) evaluated at \(x = 1/2\). The hypothesis \(a_n/n \to \infty\) means \(A\) has density zero.

---

## 3. Speculations and Negative Evidence

### 3.1 The condition limsup \(a_{n+1} - a_n = \infty\) is likely insufficient

Erdős and Graham ([ErGr80], repeated in [Er88c, p. 103]) **speculate** that the condition
\[
\limsup_{n \to \infty} (a_{n+1} - a_n) = \infty
\]
is **not sufficient** to ensure irrationality of \(S\), but they know of no counterexample. This is a key warning:

> "The answer is almost certainly affirmative [i.e., a rational sequence with this gap property exists]." — Erdős, 1988 ([Er88c])

This is **speculation**, not a theorem. No such counterexample (a rational \(S\) with \(\limsup(a_{n+1}-a_n) = \infty\) and \(a_n/n \to \infty\)) is known to this author's knowledge as of April 2026.

### 3.2 The condition \(a_n/n \to \infty\) alone: why it is hard

The condition \(a_n/n \to \infty\) is a very weak density condition. Sequences satisfying it can have gaps \(a_{n+1}-a_n\) that are bounded (e.g., \(a_n = 2n\) has \(a_n/n = 2 \to 2\), which does **not** satisfy the hypothesis, but \(a_n = n^2\) does satisfy it with gaps growing polynomially). The problem asks for something that should be true for all zero-density sequences, including those whose gaps oscillate wildly.

The main technical obstacle is that Erdős's 1981 proof breaks down when gaps are not eventually large and when density is merely \(o(1)\) rather than \(O(1/\sqrt{\log n \log\log n})\).

---

## 4. Related Literature Beyond ErdősProblems.net

### 4.1 Badea 1987: Irrationality of certain infinite series

**[Badea 1987]** C. Badea, *The irrationality of certain infinite series*, Glasgow Mathematical Journal **29** (1987), 221–228. [Cambridge Core](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/irrationality-of-certain-infinite-series/F61CA06EF543DADB8F3970EF30D9B5CC)

Badea proves the following criterion (using Brun's irrationality criterion as a tool):

**Theorem (Badea 1987):** Let \((a_n)\) and \((b_n)\) be sequences of positive integers such that
\[
a_{n+1} > \frac{b_{n+1}}{b_n} a_n^2 - \frac{b_{n+1}}{b_n} a_n + 1
\]
holds for all sufficiently large \(n\). Then \(\sum_{n=1}^\infty b_n/a_n\) is irrational.

The special case \(b_n = 1\) recovers the condition \(a_{n+1} > a_n^2 - a_n + 1\), which is related to doubly exponential growth of \((a_n)\). This applies to sequences that grow at least as fast as Sylvester-type sequences.

**Relation to Problem #260:** The Badea criterion applies to \(\sum 1/a_n\) type series and involves the \(a_n\) themselves as denominators. For Problem #260, the denominators are \(2^{a_n}\) and numerators are \(a_n\); this is not directly in the scope of Badea's criterion. Badea's condition requires super-polynomial or doubly-exponential growth of the "denominator sequence." In our problem, \(2^{a_n}\) grows doubly exponentially even when \(a_n\) grows polynomially, so the series **already converges rapidly** even for slow-growing index sequences. Thus **Badea's criterion does not directly apply** to Problem #260.

**Corollary 2 of Badea 1987** states: if \((a_n^{1/2^n})\) is eventually non-decreasing, then \(\sum 1/a_n\) is irrational. Again, this concerns sequences \(a_n\) themselves as denominators, not \(2^{a_n}\).

### 4.2 Brun's irrationality criterion (1910)

Brun's criterion (see [Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F61CA06EF543DADB8F3970EF30D9B5CC/S0017089500006868a.pdf)) states: if \(x_n, y_n\) are strictly increasing sequences of positive integers with \(x_n/y_n \nearrow \alpha < \infty\), and the sequence \(\delta_n = (x_{n+1}-x_n)/(y_{n+1}-y_n)\) is **strictly decreasing**, then \(\alpha\) is irrational.

Brun's criterion is the backbone of Badea's results. For series \(\sum c_n\), one sets \(x_n = \sum_{k=1}^n \lfloor Q_n c_k \rfloor\) for suitable denominators \(Q_n\), and verifies the monotone \(\delta_n\) condition.

**Relation to Problem #260:** The partial sums of \(S = \sum a_n/2^{a_n}\) are rational and increasing, so in principle Brun's criterion could apply if one could identify the right integer sequences \(x_n, y_n\) and verify the \(\delta\)-decreasing condition. However, the weight \(a_n\) in the numerator makes the "consecutive-difference ratio" condition very delicate. No systematic application of Brun's criterion to Problem #260 is known in the literature.

**Equivalence of Brun and Badea:** A 2008 note ([AIP Proceedings](https://pubs.aip.org/aip/acp/article-pdf/976/1/144/11868838/144_1_online.pdf)) shows that Brun's criterion and Badea's 1993 criterion are essentially equivalent (each can be derived from the other with minor modifications), confirming they represent the same underlying idea.

### 4.3 Erdős 1975 paper

**[Er75]** P. Erdős, *Some problems and results on the irrationality of the sum of infinite series*, Journal of Math. Sciences **10** (1975), 1–7.

This paper establishes: if \(\limsup_k n_k^{1/2^k} = \infty\) and \(n_k > k^{1+\varepsilon}\) for all \(k\), then \(\sum 1/2^{n_k}\) is irrational. This is the forerunner of the 1981 result; note the series here has constant numerator 1, not \(n_k\). The 1981 result extends this to the weighted sum \(\sum n_k/2^{n_k}\) under the diverging-gap or density condition.

### 4.4 Kaneko–Suzuki–Tachiya 2026: Refinements of Erdős's criterion

**[KST26]** H. Kaneko, Y. Suzuki, Y. Tachiya, *Refinements of Erdős's irrationality criterion for certain sparse infinite series*, arXiv:2601.20743 [math.NT], January 28, 2026. [arXiv](https://arxiv.org/abs/2601.20743)

This paper proves a general irrationality criterion (Theorem A / Theorem 3 therein) for sparse power series \(\sum_{n \geq 1} (a(n)+b(n))/t^n\), generalizing Erdős's unpublished Lemma 4'. The key conditions are:
- \(\limsup (a(n)+|b(n)|)^{1/n} < t\) (growth condition)
- \(\#N_a(x) = o(x)\) (density condition: the support of \(a\) has density zero)
- Various sum-decay conditions on \(a, b\)

**Relation to Problem #260:** Taking \(t = 2\), \(a(a_n) = a_n\), \(a(k) = 0\) for \(k \notin \{a_n\}\), and \(b \equiv 0\), the series in Problem #260 takes the form \(\sum_{n \geq 1} a(n)/2^n\) with \(a(n) = a_n \cdot \mathbf{1}_{\{a_n\}}(n)\). The density condition \(\#N_a(x) = o(x)\) is exactly \(a_n/n \to \infty\), i.e., the hypothesis of Problem #260. However, the growth condition requires \(a(n)^{1/n} < 2\), i.e., \(a_n < 2^n\). This is **always satisfied** since \(a_n \leq 2^{a_n}\) trivially, but more precisely \(a(n) = a_n\) grows at most polynomially in \(n\) if \(a_n = O(n^C)\), so the condition is fine in that regime.

**The critical remaining obstacle** is the condition (iii) of Theorem A:
\[
\#N_a(x_n) = o(x_n), \quad S_a(x_n) = O(x_n).
\]
Here \(S_a(x) = \sum_{n < x} |a(n)|\). For Problem #260, \(S_a(x) = \sum_{a_n < x} a_n\). If \(a_n \sim n^\alpha\) for some \(\alpha > 1\) (which satisfies \(a_n/n \to \infty\)), then \(S_a(x) = \sum_{a_n < x} a_n \sim \int_1^{x^{1/\alpha}} t^\alpha \, dt = O(x^{1+1/\alpha})\), which **exceeds** \(O(x)\) for \(\alpha < \infty\). Thus the condition \(S_a(x_n) = O(x_n)\) **fails** for polynomial-growth sequences of index \(a_n \sim n^\alpha\) with \(\alpha > 1\), unless one chooses a suitable subsequence \(x_n\) along which the density is especially thin.

More precisely, the [KST26] criterion handles sequences where the *numerators* \(a_n\) are sub-linear on average, whereas Problem #260 allows them to grow polynomially. This is a genuine gap, and the [KST26] paper does not claim to resolve Problem #260. It does prove:

**Corollary 3 of [KST26]:** If \(f(n)\) is a non-negative sequence with \(\sum_{n \leq x} f(n) = O(x(\log x)^\delta)\), then \(\sum f(n)/t^{\sigma(n)}\) is irrational. This handles slowly growing numerators but over rapidly varying exponents (divisor functions), not the \(2^{a_n}\) setting directly.

### 4.5 Kovač–Tao 2024 and related recent work

**[KT24]** V. Kovač and T. Tao, *On several irrationality problems for Ahmes series*, arXiv:2406.17593 [math.NT], June 2024. [arXiv](https://arxiv.org/pdf/2406.17593)

This paper studies Ahmes series \(\sum 1/a_k\) and irrationality sequences in the sense of Erdős–Straus. Its main results concern:
- Proving \(2^n\) is **not** a Type 3 irrationality sequence (Erdős problem #264, negative part)
- Constructing irrationality sequences with prescribed super-exponential growth
- Simultaneous rationality in higher dimensions (problems #265, #266)

**Relation to Problem #260:** The Kovač–Tao work addresses Ahmes series \(\sum 1/a_n\), not the weighted variant \(\sum a_n/2^{a_n}\). The techniques (iterative approximation, Banach space sumset arguments) are purely analytic and essentially construct rational sums; they do not directly give irrationality results for Problem #260.

**[KBK+26]** K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, *Irrationality of rapidly converging series: a problem of Erdős and Graham*, arXiv:2601.21442 [math.NT], January 29, 2026. [arXiv](https://arxiv.org/abs/2601.21442)

This paper resolves Erdős–Graham problem #264 (the series \(\sum 1/(a_n a_{n+1})\)): if \(\limsup_n a_n^{1/\phi^n} = \infty\) (where \(\phi\) is the golden ratio) and \(a_n a_{n+1} \geq n^{1+\tau}\), then \(\sum 1/(a_n a_{n+1})\) is irrational. The relevant technique is a Fourier-type/elementary argument for rapidly converging series, exploiting doubly exponential growth. This is structurally different from Problem #260's setting (single sum \(\sum a_n/2^{a_n}\) under density hypothesis only).

### 4.6 Erdős 1988 survey

In [Er88c], Erdős explicitly identifies Problem #260 as a target and states (p. 103):

> "A few years ago I proved [5] that if \(n_{k+1} - n_k \to \infty\) then [the sum \(\sum n_k/2^{n_k}\)] is irrational. The proof is not entirely trivial. **I think [the irrationality] remains true if we assume only that \(n_k/k \to \infty\)**, but unless I am overlooking a simple argument my proof breaks down."

This is the clearest first-person description of the gap between what is proved and what Problem #260 asks.

He also raises two related questions:
1. Does there exist a sequence with \(\limsup (a_{n+1}-a_n) = \infty\) for which \(\sum n_k/2^{n_k}\) is rational? (Expected: yes, but no example known.)
2. Let \(q_1 < q_2 < \cdots\) be the squarefree numbers. Is \(\sum q_k/2^{q_k}\) irrational? (This is a specific instance of Problem #260 since squarefree numbers have density \(6/\pi^2 > 0$, so actually \(a_n/n \to \pi^2/6 \neq \infty\); but Erdős states this "surely must be irrational.")

---

## 5. Structural Analysis

### 5.1 Why the problem is hard

The irrationality proof strategy for series of the form \(\sum c_n/2^n\) (or \(\sum c_n/t^n\)) typically proceeds by:
1. Assuming \(S = p/q\) is rational.
2. Multiplying by \(2^{a_N} q\) for a well-chosen \(N\), obtaining an integer \(A = 2^{a_N} q S - \text{integer} = 2^{a_N} q \sum_{n > N} a_n/2^{a_n}\).
3. Showing \(0 < A < 1\) (a contradiction) by bounding the tail.

Step 3 requires that for some \(N\),
\[
0 < q \sum_{n > N} \frac{a_n}{2^{a_n - a_N}} < 1.
\]
The dominant term in the tail is \(a_{N+1}/2^{a_{N+1}-a_N}\). If \(a_{N+1}-a_N\) is large, then this term is exponentially small, giving the contradiction easily. But if \(a_{N+1}-a_N\) is bounded (or grows slowly), the term is of order \(a_{N+1} \cdot 2^{-(a_{N+1}-a_N)}\), which could be \(\Theta(1)\), and the argument breaks.

**The condition \(a_n/n \to \infty\) does not prevent small gaps.** A sequence could have \(a_n/n \to \infty\) while still having \(a_{n+1}-a_n = O(1)\) for a positive density of \(n\) (e.g., a sequence that is eventually \(k^2\) along a sparse subsequence but fills gaps densely between them — though technically the specific example needs care to keep \(a_n/n \to \infty\)).

**Key deficiency of existing techniques:** All irrationality results in this area either require:
- Rapidly growing gaps (\(a_{n+1}-a_n \to \infty\)), or
- Sufficiently strong density control (\(a_n \gg n\sqrt{\log n \log\log n}\)), or
- Sub-linear numerators, which do not apply here since \(a_n\) can grow polynomially.

The hypothesis \(a_n/n \to \infty\) straddles all these cases and provides only the weakest possible density control.

### 5.2 The "no conspiracy" perspective

As articulated in the [ErdősProblems forum blog post by Kovač](https://www.erdosproblems.com/forum/thread/blog:4):

> "Irrationality problems are ... 'no conspiracy' problems. Almost every number is irrational, and so for a given series to end up being rational must somehow involve a massive 'conspiracy' between the summands — but how can one prove that a conspiracy does not actually occur?"

In Problem #260, a rationality "conspiracy" would require the partial sums \(\sum_{n=1}^N a_n/2^{a_n}\) to be approximated to exponential precision by a fixed rational \(p/q\). The density condition \(a_n/n \to \infty\) constrains the support to be sparse, but does not supply the "repulsion" mechanism needed to rule out conspiracies.

### 5.3 Connection to binary expansions

The value \(S = \sum_n a_n 2^{-a_n}\) can be analyzed in base 2. Write \(a_n = b_0^{(n)} + 2 b_1^{(n)} + \cdots\) in binary. Then \(a_n \cdot 2^{-a_n}\) contributes specific binary digits to \(S\). If \(S\) were rational, its binary expansion would be eventually periodic. Problem #260 thus asks: can the superposition of the binary contributions of the \(a_n\) "accidentally" produce a periodic binary expansion, given only that the index set is sparse?

This reformulation suggests connections to the theory of automatic sequences and to Mahler's method for functional equations of the form \(f(z) = z/(1-z)^2\) evaluated at \(z = 2^{-1}\) restricted to sparse support — though no fruitful connection has been identified in the literature.

---

## 6. Plausible Attack Directions

The following are **speculative** research directions. None is known to succeed.

### 6.1 Refinement of Erdős's 1981 argument

Erdős's proof for the case \(a_{n+1} - a_n \to \infty\) uses the large-gap condition to show the truncation error is small. A possible extension:

**Idea:** Replace the global condition on gaps with a *density* condition on the set of small-gap pairs. If \(a_n/n \to \infty\), then by a pigeonhole argument, most pairs must have at least moderately growing gaps. Specifically, the number of indices \(n \leq N\) with \(a_{n+1} - a_n \leq K\) is at most \(a_{N+1}/K\) (trivially), but exploiting \(a_n/n \to \infty\) might give a sharper count. One would then construct a subsequence of indices where the tail is small.

**Obstacle:** The density condition gives only \(A(x) = o(x)\), not a strong bound like \(A(x) = O(x^{1-\delta})\). Constructing a good "N" along which the tail \(\sum_{n>N} a_n / 2^{a_n - a_N}\) is small requires knowing the gaps grow quickly enough infinitely often.

### 6.2 Fourier/exponential sum methods

For rational \(S = p/q\), the identity
\[
\frac{p}{q} = \sum_{n=1}^\infty \frac{a_n}{2^{a_n}}
\]
implies \(\sum_{n=1}^\infty a_n e^{2\pi i k a_n \log 2}\) must have very specific structure for each integer \(k\). One could try to exploit Weyl-type equidistribution of \(\{k a_n \log 2 \pmod{1}\}\) for generic sparse sequences — a rational sum would force non-equidistribution. However, this approach is entirely unexplored in this setting and the relevant equidistribution results are not robust enough for zero-density sequences.

### 6.3 Padé approximation and G-functions

The generating function \(f(z) = \sum_{n \geq 1} n z^n = z/(1-z)^2\) has the property that \(\sum_n a_n z^{a_n}\) is a "restriction" of \(f\) to the index set \(\{a_n\}\). For \(z = 1/2\), this is exactly \(S\). If the sequence \((a_n)\) arose from an algebraic recurrence (e.g., \(a_n = \lfloor \alpha n^\beta \rfloor\) for algebraic \(\alpha, \beta\)), Mahler's method or G-function theory might apply, but:

- Mahler's method requires functional equations \(f(z) = R(z, f(z^k))\) for integer \(k\), which are not satisfied for generic sparse sequences.
- G-function theory applies to power series satisfying linear ODEs with polynomial coefficients, again not applicable generically.

**Verdict:** No structural reason to expect these analytic tools to work for the full generality of Problem #260.

### 6.4 The Kaneko–Suzuki–Tachiya 2026 framework

The [KST26] Theorem 3 framework requires \(S_a(x_n) = o(2^{z_n x_n})\) for suitable sequences \(x_n, z_n\). For Problem #260 with \(a(n) = a_n \mathbf{1}_{\{a_n\}}\), we have \(S_a(x) = \sum_{a_k < x} a_k\). If additionally \(\sum_{a_k < x} a_k = o(x)\) — a stronger density condition than \(A(x) = o(x)\) — then the [KST26] criterion could potentially apply along some subsequence.

**Concretely:** \(\sum_{a_k < x} a_k = o(x)\) holds, for example, if \(a_n = n^2\) (since \(\sum_{k^2 < x} k^2 \sim x^{3/2}/3 \gg x\)), so this condition **fails** for polynomial index sequences. It would hold only for very sparse sequences where the \(a_k\) in \([1,x]\) are collectively sub-linear.

**Conclusion on [KST26]:** The framework handles sequences sparser than polynomial; it does not bridge the gap to the full \(a_n/n \to \infty\) hypothesis.

### 6.5 Constructing a rational counterexample

Given Erdős–Graham's speculation that \(\limsup(a_{n+1}-a_n) = \infty\) alone may not suffice, one could attempt to explicitly construct a sequence with \(a_n/n \to \infty\) for which \(S\) is rational. Such a construction would require:

1. A rational \(r = p/q\) in the range \((0,1)\).
2. A greedy algorithm selecting \(a_1 < a_2 < \cdots\) such that \(\sum_{n=1}^N a_n/2^{a_n} < r\) at each step and \(r - \sum_{n=1}^N a_n/2^{a_n} < a_{N+1}/2^{a_{N+1}}\) to force the sequence forward.
3. Verifying \(a_n/n \to \infty\) along the constructed sequence.

No such construction has appeared in the literature. The main difficulty is that greedy selections tend to produce sequences with bounded gaps (since the remainders \(r - \sum_{k=1}^N a_k/2^{a_k}\) decay only exponentially, requiring new terms close to the previous ones). Kovač–Tao [KT24] show such constructions are possible for Ahmes series (\(\sum 1/a_n\)), but their methods do not transfer to the weighted sum \(\sum a_n/2^{a_n}\).

### 6.6 Probabilistic/generic argument

One can ask whether a "random" sequence with density going to zero (i.e., chosen so that each integer \(n\) is in the sequence with probability \(p_n\) where \(\sum_n p_n = \infty\) but \(p_n \to 0\) slowly) would almost surely give an irrational \(S\). Since the set of rationals is countable, a "random" real number is irrational almost surely. But showing that the sum \(\sum a_n/2^{a_n}\) is almost surely irrational for a random sparse sequence is a statement about measure theory on the space of sparse sequences, not a proof for all such sequences.

Such an argument could be made precise using the Borel–Cantelli lemma and the approximation theory of random series, but it would yield a generic/probabilistic result rather than the deterministic answer requested by Problem #260.

---

## 7. Summary Table of Known Results

| Condition on \((a_n)\) | Status | Source |
|---|---|---|
| \(a_{n+1} - a_n \to \infty\) | \(S\) is irrational (**proved**) | Erdős [Er81l] |
| \(a_n \gg n\sqrt{\log n \log\log n}\) | \(S\) is irrational (**proved**) | Erdős [Er81l] |
| \(\limsup a_n^{1/2^n} = \infty\) | \(S\) is irrational (**proved**, easier) | Folk result / [Er75] |
| \(a_n/n \to \infty\) (Problem #260) | **OPEN** | [Er81h], [ErGr80] |
| \(\limsup (a_{n+1}-a_n) = \infty\), \(a_n/n \to \infty\) | Likely insufficient, but **no counterexample** | Speculation in [ErGr80], [Er88c] |
| Badea criterion \(a_{n+1} > a_n^2 - a_n + 1\) | Applies to \(\sum 1/a_n\), **not** to \(\sum a_n/2^{a_n}\) | [Badea 1987] |
| KST26 criterion (Theorem 3) | Applies when \(S_a(x) = o(x)\) — stronger than \(a_n/n \to \infty\) | [KST26] Jan 2026 |

---

## 8. Open Status and Priority Assessment

Problem #260 is listed as **OPEN** on [erdosproblems.com](https://www.erdosproblems.com/260) as of February 2026. The website confirms:

> "OPEN. This is open, and cannot be resolved with a finite computation."

**Difficulty assessment:** The problem is genuinely hard. Erdős himself could not close the gap between the proved cases and the general hypothesis despite the problem being explicitly on his radar from 1974 to 1988. The 2024–2026 wave of results on nearby Erdős irrationality problems (Kovač–Tao [KT24], Kaneko–Suzuki–Tachiya [KST26], Barreto et al. [KBK+26]) all concern structurally different series or use stronger hypotheses. None resolves Problem #260.

The problem is rated as more tractable than the fully open problems #68 (irrationality of \(\sum 1/(2^n-1)\)) or #69 (irrationality of \(\sum 1/(p-1)\) over primes \(p\)), which require deep number-theoretic input. Problem #260 is "purely combinatorial" in flavor — it depends only on the density and spacing of the index set, not on arithmetic properties — but this makes it paradoxically harder to attack by classical number-theoretic methods.

---

## 9. References (with URLs)

1. **[Er81l]** P. Erdős, *Sur l'irrationalité d'une certaine série*, C. R. Acad. Sci. Paris Sér. I Math. **292** (1981), 765–768. *(Primary source; not freely available online.)*

2. **[Er88c]** P. Erdős, *On the irrationality of certain series: problems and results*, in *Number Theory and Combinatorics*, World Scientific, 1988, pp. 102–109. PDF: https://www.renyi.hu/~p_erdos/1988-22.pdf

3. **[ErGr80]** P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, Monographies de L'Enseignement Mathématique **28**, Geneva, 1980.

4. **[Er75]** P. Erdős, *Some problems and results on the irrationality of the sum of infinite series*, Journal of Math. Sciences **10** (1975), 1–7.

5. **[erdosproblems260]** Erdős Problems website, Problem #260: https://www.erdosproblems.com/260 (last edited 1 February 2026)

6. **[erdosproblems260tex]** LaTeX source of Problem #260 statement: https://www.erdosproblems.com/latex/260

7. **[erdosproblems-blog4]** V. Kovač, *Paul Erdős and irrationality problems for series*, ErdősProblems.com blog, February 2, 2026: https://www.erdosproblems.com/forum/thread/blog:4

8. **[Badea1987]** C. Badea, *The irrationality of certain infinite series*, Glasgow Math. J. **29** (1987), 221–228. https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/irrationality-of-certain-infinite-series/F61CA06EF543DADB8F3970EF30D9B5CC (DOI: 10.1017/S0017089500006868)

9. **[Badea1987PDF]** Full text PDF: https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F61CA06EF543DADB8F3970EF30D9B5CC/S0017089500006868a.pdf/the-irrationality-of-certain-infinite-series.pdf

10. **[Badea1993]** C. Badea, *A theorem on irrationality of infinite series and applications*, Acta Arith. **LXIII** (1993), 313–323. https://eudml.org/doc/206523

11. **[BrunBadea]** *The irrationality criteria of Brun and Badea are essentially equivalent*, AIP Conf. Proc. **976** (2008), 144. https://pubs.aip.org/aip/acp/article-pdf/976/1/144/11868838/144_1_online.pdf

12. **[KST26]** H. Kaneko, Y. Suzuki, Y. Tachiya, *Refinements of Erdős's irrationality criterion for certain sparse infinite series*, arXiv:2601.20743 [math.NT], January 28, 2026. https://arxiv.org/abs/2601.20743 (PDF: https://arxiv.org/pdf/2601.20743)

13. **[KT24]** V. Kovač, T. Tao, *On several irrationality problems for Ahmes series*, arXiv:2406.17593 [math.NT], June 2024. https://arxiv.org/pdf/2406.17593

14. **[KBK+26]** K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, *Irrationality of rapidly converging series: a problem of Erdős and Graham*, arXiv:2601.21442 [math.NT], January 29, 2026. https://arxiv.org/abs/2601.21442

15. **[Tao2024blog]** T. Tao, *On several irrationality problems for Ahmes series* [blog post], November 27, 2024. https://terrytao.wordpress.com/2024/11/27/on-several-irrationality-problems-for-ahmes-series/

16. **[Hancl1993]** J. Hančl, *Criterion for irrational sequences*, J. Number Theory **43** (1993), 88–92.

17. **[Duverney2002]** D. Duverney, *Irrationality of fast converging series of rational numbers*, J. Math. Sci. Tokyo **8** (2001), 295–313. https://www.ms.u-tokyo.ac.jp/journal/pdf/jms080206.pdf

18. **[Butler2015]** L. A. Butler, *First order irrationality criteria for series*, J. Logic Analysis **7:1** (2015). http://logicandanalysis.org/index.php/jla/article/view/233 (PDF: https://math.hawaii.edu/home/jla/233-798-1-PB.pdf)

19. **[Va99]** *Some of Paul's Favorite Problems* (conference booklet, Budapest 1999). Problem 1.33 restates #260 with \(a_{n+1}-a_n \to \infty\).

20. **[Kovac2025slides]** V. Kovač, *Several irrationality problems for Ahmes series* (CANT 2025 slides), May 20, 2025. https://web.math.pmf.unizg.hr/~vjekovac/slides/Several_irrationality_problems_CANT_2025.pdf

---

*Memo prepared for the Unsolved Math Lab, 2026-04-14. All claims attributed to original sources; speculative directions are clearly labelled.*
