# Erdős Problem #260

## Metadata
- Problem ID: 260
- Source: [Erdős Problems #260](https://www.erdosproblems.com/260)
- Canonical statement source: [LaTeX source for #260](https://www.erdosproblems.com/latex/260)
- Status: open
- Area: number theory, irrationality, sparse weighted binary series
- Last updated in this repo: 2026-04-14

## Statement
Let \(a_1<a_2<\cdots\) be an increasing sequence such that \(a_n/n\to\infty\). Is the sum
\[
\sum_{n=1}^{\infty}\frac{a_n}{2^{a_n}}
\]
irrational? ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

## Confirmed facts
Erdős proved irrationality under each of the stronger assumptions \(a_{n+1}-a_n\to\infty\) and \(a_n\gg n\sqrt{\log n\log\log n}\). ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

Erdős later wrote that he believed the full hypothesis \(a_n/n\to\infty\) should still imply irrationality, but that his proof broke down there, and he also remarked that a rational example with \(\limsup(a_{n+1}-a_n)=\infty\) was probably possible. ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

Recent adjacent papers do not settle the full problem. The 2026 Kaneko–Suzuki–Tachiya criterion is relevant only under an additional weighted-mass condition, while the nearby 2024 and 2026 papers of Kovač–Tao and Barreto–Kang–Kim–Kovač–Zhang treat structurally different series. ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743)) ([Kovač–Tao 2024 PDF](https://arxiv.org/pdf/2406.17593)) ([Barreto–Kang–Kim–Kovač–Zhang 2026](https://arxiv.org/abs/2601.21442))

## Rigorous reductions
Let \(A(x)=\#\{n:a_n\le x\}\). Then
\[
\frac{a_n}{n}\to\infty \quad\Longleftrightarrow\quad A(x)=o(x).
\]
So Problem 260 can be read as a weighted sparse-support irrationality problem for \(\sum m\mathbf 1_A(m)/2^m\). This equivalence is proved in the referee enhancement note from this sprint and is consistent with the canonical formulation. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

Defining \(c(m)=m\mathbf 1_A(m)\), the series becomes \(\sum c(m)/2^m\). The Kaneko–Suzuki–Tachiya theorem applies whenever there exists a sequence \(x_j\to\infty\) such that
\[
\sum_{a_n<x_j} a_n = O(x_j)
\quad\text{and}\quad
A(x_j)=o(x_j).
\]
This gives an exact route by which the 2026 sparse-power-series framework can prove irrationality for special families, but not yet for the full hypothesis of Problem 260. ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743))

## Referee-strengthened propositions
There exists a strictly increasing sequence with \(a_n/n\to\infty\), infinitely many gap-1 steps, and also \(\limsup(a_{n+1}-a_n)=\infty\). One explicit example is obtained by taking the union of blocks \([k^3,k^3+k]\cap\mathbb N\). This shows zero density alone does not force a tail geometry suitable for the classic truncation argument. This proposition was derived in the referee enhancement note for this repo sprint.

If
\[
\limsup_{n\to\infty}\frac{a_{n+1}-a_n}{\log_2(a_{n+1}+1)}>1,
\]
then \(\sum a_n/2^{a_n}\) is irrational. The proof is a direct tail estimate after clearing denominators: for infinitely many \(N\), the rescaled tail becomes a positive integer strictly between 0 and 1. This proposition was derived in the referee enhancement note for this repo sprint.

In particular, the easier sufficient condition
\[
a_{n+1}-a_n-\log_2(a_{n+1}+1)\to\infty
\]
also implies irrationality. This is weaker than Erdős’s published diverging-gap theorem but is fully explicit and easy to verify in examples.

## What remains open
No fully checkable proof of the full problem was obtained in this sprint, and the repo should continue to treat the statement under the bare hypothesis \(a_n/n\to\infty\) as open. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260)) ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

The key obstruction is that zero density can coexist with infinitely many tiny gaps, so existing tail-based methods and current sparse-power-series criteria do not automatically close the problem. ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743))

## Repo status
- canonical statement recovered
- theorem-level literature checked
- referee corrections applied
- new partial propositions recorded
- no full resolution claimed
