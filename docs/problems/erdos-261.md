# Erdős Problem #261

## Metadata
- Problem ID: 261
- Source: [Erdős Problems #261](https://www.erdosproblems.com/261)
- Status: partially solved, with major open subquestions
- Area: number theory, binary representations, Diophantine equations
- Last updated in this repo: 2026-04-14

## Statement
Are there infinitely many \(n\) such that there exists some \(t\ge 2\) and distinct integers \(a_1,\ldots,a_t\ge 1\) such that
\[
\frac{n}{2^n}=\sum_{k=1}^{t}\frac{a_k}{2^{a_k}}?
\]
Is this true for all \(n\)? Is there a rational \(x\) such that
\[
x=\sum_{k=1}^{\infty}\frac{a_k}{2^{a_k}}
\]
has at least \(2^{\aleph_0}\) solutions? ([Erdős Problems #261](https://www.erdosproblems.com/261))

## What is solved
The first question has a yes answer. Borwein and Loring proved an explicit infinite family: for every \(M>2\), setting \(n=2^M-M-1\) gives a valid representation, so infinitely many such \(n\) exist. ([Borwein–Loring 1990 PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

Tengely, Ulas, and Zygadło proved that for fixed \(k\), only finitely many solutions exist, established the bound \(n\le 2^{k+1}-k-2\), enumerated all solutions for \(k\le 8\), and verified computationally that every \(n\le 10^4\) has a representation. ([arXiv:2008.01501](https://arxiv.org/abs/2008.01501))

They also constructed an infinite set of \(k\) values for which the equation has at least five distinct solutions, and produced infinitely many rationals with at least nine representations. ([arXiv:2008.01501](https://arxiv.org/abs/2008.01501))

## What remains open
It is still open whether every positive integer \(n\) has such a representation. ([Erdős Problems #261](https://www.erdosproblems.com/261)) ([arXiv:2008.01501](https://arxiv.org/abs/2008.01501))

It is also still open whether some rational \(x\) has uncountably many representations of the form \(\sum a_k/2^{a_k}\). ([Erdős Problems #261](https://www.erdosproblems.com/261)) ([Borwein–Loring 1990 PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

Borwein and Loring showed a dense set of irrationals with uncountably many representations, but that does not resolve the rational case because rational representations satisfy strong logarithmic gap restrictions. ([Borwein–Loring 1990 PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

## Structural insight
Question 261 splits naturally into three layers:
- existence for infinitely many \(n\), already solved
- existence for every \(n\), still open
- extreme multiplicity for rational targets, still open

This makes 261 a good benchmark problem for a frontier-math pipeline because it contains one settled subproblem, one computation-supported conjectural zone, and one representation-theoretic extremal question. ([Erdős Problems #261](https://www.erdosproblems.com/261)) ([arXiv:2008.01501](https://arxiv.org/abs/2008.01501)) ([Borwein–Loring 1990 PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

## Attack directions
- dynamics of the Borwein–Loring greedy process and Conjecture 1
- extension of the \(n\le 10^4\) verification to much larger ranges with structural logging
- study of rational multi-representation obstructions under the logarithmic gap law

## Repo status
- canonical statement recovered
- theorem status separated by subquestion
- main literature traced to 1990 and 2020
- research memo: `research/261/2026-04-14-research-memo.md`
