# Erdős 260 and 261 referee enhancement

## Executive result
This referee pass strengthened the repo materially, but it did not honestly resolve the remaining open parts of Erdős Problems 260 and 261. Problem 260 remains open under the full hypothesis \(a_n/n\to\infty\), while Problem 261 still has two open subquestions: universal solvability for all \(n\), and continuum-many representations for some rational target. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260)) ([Erdős Problems #261](https://www.erdosproblems.com/261))

## What changed
The main mathematical gain was not a fake one-shot settlement, but a referee-grade cleanup of which statements are theorem-level, which are conditional, and which formulas had to be corrected. ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)) ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)) ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

For Problem 261, the earlier memo’s infinite-family formula was corrected to the true weighted identity
\[
\frac{n}{2^n}=\sum_{j=1}^{M-1}\frac{n+j}{2^{n+j}},\qquad n=2^M-M-1,
\]
which is the actual Borwein–Loring theorem proving that infinitely many \(n\) exist. ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

For Problem 260, the referee pass extracted a clean zero-density reformulation and replaced a too-loose discussion of rapid growth by an explicit directly proved irrationality criterion under infinitely many super-logarithmic gaps. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260)) ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

## Problem 260
The canonical source still gives only two stronger sufficient conditions due to Erdős: diverging gaps and the lower bound \(a_n\gg n\sqrt{\log n\log\log n}\). ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

The strongest new rigorous proposition from this pass is the following criterion: if
\[
\limsup_{n\to\infty}\frac{a_{n+1}-a_n}{\log_2(a_{n+1}+1)}>1,
\]
then \(\sum a_n/2^{a_n}\) is irrational. The proof is short and exact: after clearing denominators at a well-chosen truncation index, the tail becomes a positive integer that is also forced below 1. This is not the full Erdős problem, but it is a clean theorem-grade addition.

A second useful proposition shows that zero density is genuinely weak. There exists a strictly increasing sequence with \(a_n/n\to\infty\), infinitely many gaps equal to 1, and also \(\limsup(a_{n+1}-a_n)=\infty\), so zero density alone does not yield the regular gap geometry that naive tail arguments want.

A third clarified point is structural rather than new: the Kaneko–Suzuki–Tachiya framework applies exactly when the weighted support mass \(\sum_{a_n<x_j} a_n\) is \(O(x_j)\) along some scale, in addition to sparse support. That extra hypothesis fails for standard polynomial-growth model families, which explains why the 2026 theorem does not already settle Problem 260. ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743))

## Problem 261
Question A is settled, and the referee pass now presents it cleanly. The infinite family is not an unweighted geometric identity but a weighted binary identity, and the distinction matters mathematically. ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

The strongest new rigorous addition here is a rigidity theorem for fixed \(k\): if a \(k\)-term solution exists and \(n\ge 2^k-k\), then the solution must be exactly the Borwein–Loring family
\[
n=2^{k+1}-k-2,
\qquad
 a_i=n+i	ext{ for }1\le i\le k.
\]
This combines the Tengely–Ulas–Zygadło forced-prefix theorem with a new exact tail identity derived in the referee pass. ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)) ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

This is a real enhancement because it converts “here is one infinite family” into “in the large-\(n\), fixed-\(k\) regime, that family is the only possibility.” That is theorem-grade sharpening, not just exposition.

## Honest verdict
The two open parts were not resolved here. Problem 260 remains open in its full generality, and for Problem 261 the questions “is this true for all \(n\)?” and “does some rational have \(2^{\aleph_0}\) representations?” remain open. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260)) ([Erdős Problems #261](https://www.erdosproblems.com/261))

What the referee pass did accomplish is the kind of upgrade that matters before any public math claim:
- corrected a material formula in 261
- removed conditional or overstated phrasing
- added explicit theorem-grade partial results
- clarified exactly where current machinery fails for 260
- clarified exactly which subquestions of 261 are genuinely solved

## Next mathematical step
The highest-leverage continuation is now clear.
- For 260: develop obstruction lemmas around weighted sparse support beyond the current \(O(x)\) mass threshold, or search for engineered rational counterexamples with mixed micro-gaps and macro-gaps.
- For 261: build a solver around the greedy dynamics and the new rigidity theorem, then push the verified range far beyond \(10^4\) while logging structural invariants that might support a proof for all \(n\). ([Kaneko–Suzuki–Tachiya 2026 PDF](https://arxiv.org/pdf/2601.20743)) ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501))

On referee standards, this sprint produced stronger mathematics than before, but not a legitimate claim of full settlement.
