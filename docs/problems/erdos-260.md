# Erdős Problem #260

## Metadata
- Problem ID: 260
- Source: [Erdős Problems #260](https://www.erdosproblems.com/260)
- Canonical statement source: [LaTeX source for #260](https://www.erdosproblems.com/latex/260)
- Status: open
- Area: number theory, irrationality, sparse binary-type series
- Last updated in this repo: 2026-04-14

## Statement
Let \(a_1<a_2<\cdots\) be an increasing sequence such that \(a_n/n\to\infty\). Is the sum
\[
\sum_{n=1}^{\infty}\frac{a_n}{2^{a_n}}
\]
irrational? ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

## What is known
Erdős proved the irrationality under either of two stronger assumptions: \(a_{n+1}-a_n\to\infty\) or \(a_n\gg n\sqrt{\log n\log\log n}\). ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

Erdős later stated that he believed the full \(a_n/n\to\infty\) hypothesis should still imply irrationality, but that his proof broke down there. ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

The stronger-condition literature and nearby modern papers do not settle the full problem. In particular, recent work on sparse irrationality criteria and related Erdős irrationality problems does not cover the full \(a_n/n\to\infty\) range required here. ([arXiv:2601.20743](https://arxiv.org/abs/2601.20743)) ([arXiv:2406.17593](https://arxiv.org/pdf/2406.17593)) ([arXiv:2601.21442](https://arxiv.org/abs/2601.21442))

## Important cautions
Badea's Brun-style criterion is a useful nearby irrationality tool for series of the form \(\sum b_n/a_n\), but it does not directly apply here because the denominators in Problem 260 are \(2^{a_n}\), not \(a_n\) themselves. ([Glasgow Mathematical Journal](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/irrationality-of-certain-infinite-series/F61CA06EF543DADB8F3970EF30D9B5CC))

Erdős and Graham speculated that the much weaker condition \(\limsup (a_{n+1}-a_n)=\infty\) is probably not sufficient, but no counterexample is recorded on the canonical problem page. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

## Working interpretation
This problem is a zero-density support irrationality question for the weighted binary series \(\sum a_n 2^{-a_n}\). The challenge is that zero density alone does not force long enough gaps often enough for the classic tail-estimate contradiction to work. ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

## Attack directions
- Gap-refinement program: try to show zero density guarantees enough exceptionally good truncation points for an Erdős-style contradiction. ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))
- Sparse-power-series program: test whether the Kaneko–Suzuki–Tachiya framework can be extended from sublinear cumulative weights to the weighted support sizes appearing here. ([arXiv:2601.20743](https://arxiv.org/abs/2601.20743))
- Counterexample program: search for rational constructions with sparse but carefully engineered support, motivated by Erdős–Graham’s speculation that some weaker gap conditions may fail. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

## Repo status
- canonical statement recovered
- literature status checked
- no full resolution found
- research memo: `research/260/2026-04-14-research-memo.md`
