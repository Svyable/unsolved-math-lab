# Erdős Problem #261

## Metadata
- Problem ID: 261
- Source: [Erdős Problems #261](https://www.erdosproblems.com/261)
- Status: partially solved, with major open subquestions
- Area: number theory, weighted binary representations, Diophantine equations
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

## Confirmed facts
Question A is solved affirmatively. For every integer \(M\ge 3\), setting \(n=2^M-M-1\) gives the exact identity
\[
\frac{n}{2^n}=\sum_{j=1}^{M-1}\frac{n+j}{2^{n+j}},
\]
so infinitely many such \(n\) exist. ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

For fixed \(k\), Tengely, Ulas, and Zygadło proved that every \(k\)-term solution satisfies \(n\le 2^{k+1}-k-2\), hence only finitely many solutions exist for each fixed \(k\). They also proved the structural constraints \(n+1\le a_1\le n+3\), \(2^{a_k-a_{k-1}}\mid a_k\), and, more generally, if \(n\ge 2^{j+1}-j\) with \(1\le j<k\), then \(a_i=n+i\) for \(1\le i\le j\). ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501))

They completely enumerated all solutions for \(2\le k\le 8\), verified computationally that every \(2\le n\le 10^4\) has a representation, constructed infinitely many \(k\) with at least five solutions, and produced infinitely many rationals with at least nine representations. ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501))

Borwein and Loring also proved that rational nonterminating representations satisfy a logarithmic upper-gap restriction, while a dense set of irrationals has uncountably many representations. ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

## Referee-strengthened propositions
Assume
\[
\frac{n}{2^n}=\sum_{i=1}^k\frac{a_i}{2^{a_i}},\qquad a_1<\cdots<a_k,
\]
and that \(a_i=n+i\) for \(1\le i\le k-1\). Then the last term must satisfy
\[
\frac{a_k}{2^{a_k}}=\frac{n+k+1-2^k}{2^{n+k-1}}.
\]
Equivalently, if \(d=a_k-(n+k-1)\ge 1\), then
\[
(2^d-1)(n+k+1-2^k)=2^k+d-2.
\]
This exact tail identity was derived in the referee enhancement note for this sprint.

If a \(k\)-term solution exists and \(n\ge 2^k-k\), then necessarily
\[
n=2^{k+1}-k-2,
\qquad
 a_i=n+i\quad (1\le i\le k).
\]
So throughout the whole range \(n\ge 2^k-k\), the only possible \(k\)-term solution is the Borwein–Loring family. This rigidity proposition combines the Tengely–Ulas–Zygadło forced-prefix theorem with the exact tail identity derived in the referee note. ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)) ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

## What remains open
It remains open whether every positive integer \(n\) has such a representation. The current safe formulation is that this is known computationally for \(n\le 10^4\), but not proved in general. ([Erdős Problems #261](https://www.erdosproblems.com/261)) ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501))

It also remains open whether some rational \(x\) has at least \(2^{\aleph_0}\) representations of the form \(x=\sum a_k/2^{a_k}\). Borwein–Loring’s classical work discusses weaker rational multiplicity questions and proves continuum multiplicity only for a dense set of irrational targets, not for any rational one. ([Erdős Problems #261](https://www.erdosproblems.com/261)) ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

Borwein–Loring Conjecture 1 and Tengely–Ulas–Zygadło’s later conjectures remain open, so the repo should not upgrade any “all \(n\)” or large-multiplicity rational claim beyond conjectural status. ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)) ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501))

## Repo status
- solved infinite-family formula corrected
- theorem-level facts separated from heuristic commentary
- new rigidity proposition recorded
- open parts explicitly preserved as open
