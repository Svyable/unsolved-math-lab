# Referee enhancement for Erdős Problem 260

## Confirmed facts

The canonical problem asks: if \(a_1<a_2<\cdots\) is increasing and \(a_n/n\to\infty\), must \(\sum_{n\ge1} a_n/2^{a_n}\) be irrational? ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

The canonical source records two theorem-level sufficient conditions proved by Erdős: irrationality holds if either \(a_{n+1}-a_n\to\infty\) or \(a_n\gg n\sqrt{\log n\log\log n}\). ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

Erdős later wrote that he believed the full \(n_k/k\to\infty\) hypothesis should still suffice, but that his proof broke down there. In the same passage he asked whether there can exist a rational example with \(\limsup (n_{k+1}-n_k)=\infty\), adding that the answer is “almost certainly affirmative.” ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

The 2026 Kaneko–Suzuki–Tachiya paper proves and generalizes Erdős’s Theorem A for sparse power series, but it does not claim to solve Problem 260. Its relevant integer-base criterion requires, for \(\sum (a(n)+b(n))/t^n\), not only sparse support but also a weighted partial-sum condition of the shape \(S_a(x_n),S_b(x_n)=O(x_n)\) in Theorem A, or more generally \(o(t^{z_n}x_n)\) in Theorem 3. ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743))

The nearby 2024–2026 papers checked in the repo remain adjacent rather than decisive: Kovač–Tao study Ahmes series \(\sum 1/a_k\) and related perturbation questions, not weighted binary series \(\sum a_n/2^{a_n}\), while Barreto–Kang–Kim–Kovač–Zhang treat \(\sum 1/(a_n a_{n+1})\) under doubly-exponential growth hypotheses. ([Kovač–Tao 2024 PDF](https://arxiv.org/pdf/2406.17593)) ([Barreto–Kang–Kim–Kovač–Zhang 2026](https://arxiv.org/abs/2601.21442))

## Corrected/softened claims

1. The research memo’s sentence claiming that the problem page explicitly says “OPEN. This is open, and cannot be resolved with a finite computation” should be weakened. The raw fetched problem page currently shows only the teaser and metadata table, not that quoted sentence, so the quote is not presently supported by the fetched page text. ([Erdős Problem #260](https://www.erdosproblems.com/260))

2. The memo’s Section 2.2 overreaches when it says that a doubly-exponential criterion for \(\sum 2^{-a_n}\) transfers to \(\sum a_n2^{-a_n}\) merely “by comparison.” That transfer is plausible but was not actually justified from the cited source; below I give a direct proof of a usable weighted criterion instead.

3. The memo’s discussion of the Kaneko–Suzuki–Tachiya framework identifies the right obstruction but states the root-growth check in the wrong variable. For Problem 260 one should set \(c(m)=m\mathbf 1_A(m)\), where \(A=\{a_n:n\ge1\}\), so \(c(m)^{1/m}\to1\) along the support and the growth hypothesis \(\limsup c(m)^{1/m}<2\) is automatic; the real obstruction is the weighted support-sum condition \(\sum_{a_n<x} a_n=O(x)\) along a suitable scale. ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743))

4. The sentence suggesting that one might rescue the Kaneko–Suzuki–Tachiya route for polynomial-type sequences by choosing a special subsequence \(x_n\) is too optimistic as written. For standard model families such as \(a_n\asymp n^\alpha\) with \(\alpha>1\), the weighted sum below level \(x\) is of order \(x^{1+1/\alpha}\), so no subsequence can force an \(O(x)\) bound.

## Strengthened propositions

### Proposition 1: zero-density reformulation

Let \(A(x)=\#\{n:a_n\le x\}\). Then
\[
\frac{a_n}{n}\to\infty \quad\Longleftrightarrow\quad A(x)=o(x).
\]

**Proof.** If \(a_n/n\to\infty\), then for every \(\varepsilon>0\) we have \(n\le \varepsilon a_n\) for all large \(n\). If \(a_n\le x<a_{n+1}\), then \(A(x)=n\le \varepsilon a_n\le \varepsilon x\) for all large \(x\), hence \(A(x)=o(x)\). Conversely, if \(A(x)=o(x)\), then at \(x=a_n\) one has \(n=A(a_n)=o(a_n)\), so \(a_n/n\to\infty\). \(\square\)

This equivalence is worth elevating from background commentary to a formal reduction, because it isolates Problem 260 as a weighted sparse-support irrationality question. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

### Proposition 2: zero density does not force usable gaps

There exists a strictly increasing sequence \((a_n)\) such that \(a_n/n\to\infty\), \(a_{n+1}-a_n=1\) for infinitely many \(n\), and also \(\limsup_{n\to\infty}(a_{n+1}-a_n)=\infty\).

**Construction.** Let
\[
A=\bigcup_{k\ge1}[k^3,k^3+k]\cap\mathbb N,
\]
and enumerate \(A\) increasingly as \(a_1<a_2<\cdots\).

Up to height \(N^3\), the set contributes at most
\[
\sum_{k\le N}(k+1)=O(N^2)=O(x^{2/3}),
\]
so \(A(x)=o(x)\). By Proposition 1 this gives \(a_n/n\to\infty\). Inside each block \([k^3,k^3+k]\) there are gaps equal to \(1\), hence \(a_{n+1}-a_n=1\) infinitely often. Between consecutive blocks the gap is
\[
(k+1)^3-(k^3+k)=3k^2+2k+1\to\infty,
\]
so \(\limsup (a_{n+1}-a_n)=\infty\).

This explicit example sharpens the main obstacle: the hypothesis \(a_n/n\to\infty\) is compatible with arbitrarily large gaps and with infinitely many tiny gaps simultaneously, so no argument may assume a regularly improving tail geometry from density alone.

### Proposition 3: a direct logarithmic-gap irrationality criterion

Let
\[
S=\sum_{n=1}^{\infty}\frac{a_n}{2^{a_n}}
\]
for a strictly increasing sequence of positive integers. If
\[
\limsup_{n\to\infty}\frac{a_{n+1}-a_n}{\log_2(a_{n+1}+1)}>1,
\]
then \(S\) is irrational.

**Proof.** Assume for contradiction that \(S=p/q\in\mathbb Q\) with \(q\ge1\). For each \(N\), the quantity
\[
I_N:=q2^{a_N}\sum_{n\le N}\frac{a_n}{2^{a_n}}
\]
is an integer, and since \(q2^{a_N}S=p2^{a_N}\in\mathbb Z\), the tail quantity
\[
T_N:=q2^{a_N}\sum_{n>N}\frac{a_n}{2^{a_n}}
=q\sum_{n>N}a_n2^{a_N-a_n}
\]
is also a positive integer.

Write \(g_N=a_{N+1}-a_N\). Because the sequence is strictly increasing in \(\mathbb N\), we have \(a_{N+1+m}\ge a_{N+1}+m\) for every \(m\ge0\). Therefore
\[
\sum_{n>N}a_n2^{a_N-a_n}
\le
\sum_{m=0}^{\infty}(a_{N+1}+m)2^{-(g_N+m)}
=2^{1-g_N}(a_{N+1}+1).
\]
Hence
\[
0<T_N\le q\,2^{1-g_N}(a_{N+1}+1).
\]

Now choose \(\delta>0\) and infinitely many \(N\) such that
\[
g_N\ge (1+\delta)\log_2(a_{N+1}+1).
\]
For these \(N\),
\[
T_N\le 2q(a_{N+1}+1)^{-\delta}\to0.
\]
So for all sufficiently large such \(N\), one gets \(0<T_N<1\), contradicting the fact that \(T_N\) is a positive integer. Therefore \(S\notin\mathbb Q\). \(\square\)

This proposition is weaker than Erdős’s published theorem under \(a_{n+1}-a_n\to\infty\), but it is fully checkable from a one-line tail estimate and is strong enough to salvage several “very sparse” regimes that the current memo discussed only heuristically.

### Corollary 3.1

If
\[
a_{n+1}-a_n-\log_2(a_{n+1}+1)\to\infty,
\]
then \(\sum a_n/2^{a_n}\) is irrational.

This is immediate from Proposition 3.

### Proposition 4: an exact reduction to Kaneko–Suzuki–Tachiya

Let \(A=\{a_n:n\ge1\}\) and define
\[
c(m)=m\mathbf 1_A(m).
\]
Then
\[
\sum_{m=1}^{\infty}\frac{c(m)}{2^m}=
\sum_{n=1}^{\infty}\frac{a_n}{2^{a_n}}.
\]
By Theorem A of Kaneko–Suzuki–Tachiya, this series is irrational whenever there exists a sequence \(x_j\to\infty\) such that
\[
\sum_{a_n<x_j} a_n = O(x_j)
\quad\text{and}\quad
A(x_j)=o(x_j).
\]

**Justification.** In the notation of Theorem A, take \(t=2\), \(a(m)=c(m)\), and \(b(m)=0\). Then \(a(m)\ge0\), \(#N_a=\infty\), and \(\limsup c(m)^{1/m}=1<2\). The condition \(S_a(x_j)=O(x_j)\) is exactly \(\sum_{a_n<x_j}a_n=O(x_j)\), while \(#N_a(x_j)=o(x_j)\) is exactly \(A(x_j)=o(x_j)\). Thus the theorem applies verbatim. ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743))

A useful consequence is negative: for model families \(a_n\asymp n^\alpha\) with \(\alpha>1\), one has
\[
\sum_{a_n<x} a_n \asymp x^{1+1/\alpha},
\]
so Proposition 4 cannot apply there. Indeed, if \(N\asymp x^{1/\alpha}\), then
\[
\sum_{n\le N} n^\alpha \asymp N^{\alpha+1}\asymp x^{1+1/\alpha}.
\]

## Obstacles

The present sources still leave a real gap between known theorems and Problem 260 itself. Erdős’s own 1988 summary says exactly that he expected the \(n_k/k\to\infty\) statement to remain true but that his proof failed there, and the same paragraph highlights the unresolved possibility of rational examples with unbounded gaps. ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

Proposition 2 explains why a naive tail argument is unlikely to succeed from zero density alone: density zero does not prevent infinitely many gap-1 steps, even while allowing \(\limsup\) gaps to diverge.

Proposition 4 explains why the 2026 sparse-power-series criterion does not close the problem in natural polynomial and near-polynomial regimes: the support can be sparse enough, yet the weighted cumulative mass \(\sum_{a_n<x} a_n\) is still far too large. ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743))

The nearby modern papers checked here do not bridge that gap, because they address different series classes: unweighted Ahmes-type sums in one case and rapidly convergent product-denominator series in the other. ([Kovač–Tao 2024 PDF](https://arxiv.org/pdf/2406.17593)) ([Barreto–Kang–Kim–Kovač–Zhang 2026](https://arxiv.org/abs/2601.21442))

## Verdict

No fully checkable proof of the full Erdős Problem 260 was obtained.

The canonical note is basically sound on the headline status, but it should be tightened in three places: remove the unsupported explicit “OPEN” quotation from the problem page, replace the unsupported weighted doubly-exponential claim by Proposition 3 or Corollary 3.1, and correct the Kaneko–Suzuki–Tachiya applicability discussion so that the automatic root-growth condition is separated from the genuinely difficult weighted-mass condition. ([Erdős Problem #260](https://www.erdosproblems.com/260)) ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743))

The strongest new theorem-grade additions from this referee pass are Proposition 2, which gives a clean obstruction example, Proposition 3, which supplies a direct rigorous irrationality criterion under infinitely many super-logarithmic gaps, and Proposition 4, which states the exact extra hypothesis needed to import the 2026 sparse-power-series machinery.
