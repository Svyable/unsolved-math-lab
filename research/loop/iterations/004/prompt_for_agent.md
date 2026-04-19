# multi_tail_rigidity

## Description
Extend exact tail identity to multiple non-consecutive terms

## Target Problem
261

## Success Criteria
- Derive exact two-tail identity
- Classify solutions for k=9,10

---

## Your Task

## Task: Extend tail identity for Problem 261

You are working on Erdős Problem 261: binary representations
n/2^n = sum a_k/2^{a_k}.

### Context
=== ../../docs/problems/erdos-261.md ===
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



=== ../../research/261/2026-04-14-referee-enhancement.md ===
# Referee enhancement note for Erdős Problem 261

## Confirmed facts

The current canonical status is: Question A (infinitely many \(n\)) is solved affirmatively, while Question B (all \(n\)) and the current site’s rational-cardinality question remain open ([Erdős Problems #261](https://www.erdosproblems.com/261), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf), [Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)).

Borwein and Loring proved an explicit infinite family: for every integer \(M\ge 3\), the choice \(n=2^M-M-1\) yields a valid finite representation of \(n/2^n\) as a sum of distinct terms \(a/2^a\), so Question A has a theorem-level yes answer ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

For fixed \(k\), Tengely, Ulas, and Zygadło proved that every \(k\)-term solution satisfies \(n\le 2^{k+1}-k-2\), hence only finitely many \((n,a_1,\dots,a_k)\) occur for each fixed \(k\) ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)).

They also proved the sharp initial-structure constraints \(n+1\le a_1\le n+3\), \(2^{a_k-a_{k-1}}\mid a_k\), and, more generally, if \(n\ge 2^{j+1}-j\) with \(1\le j<k\), then \(a_i=n+i\) for \(1\le i\le j\) ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)).

They completely enumerated all solutions for \(2\le k\le 8\), verified computationally that every \(2\le n\le 10^4\) has at least one representation, constructed infinitely many \(k\) with at least five solutions, and produced infinitely many rationals with at least nine representations ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)).

Borwein and Loring proved that every rational nonterminating \(*\)-binary representation has only logarithmic-size gaps, while they also produced a dense set of irrationals with uncountably many representations ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

## Corrected/softened claims

The research memo’s Borwein–Loring family formula must be corrected: the right-hand side is a weighted sum \(\sum (n+j)/2^{n+j}\), not an unweighted geometric sum \(\sum 2^{-(n+j)}\) ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

Concretely, the correct solved family is
\[
\frac{n}{2^n}=\sum_{j=1}^{M-1}\frac{n+j}{2^{n+j}},\qquad n=2^M-M-1,
\]
not \(\frac{n}{2^n}=\sum_{j=1}^{M-1}2^{-(n+j)}\) ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

The historical discussion should be separated more carefully from the modern site formulation: Borwein–Loring discuss a weaker rational-multiplicity question (“two solutions”) and a separate unbounded-gap question, whereas the current Erdős Problems page asks whether some rational has at least \(2^{\aleph_0}\) representations ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf), [Erdős Problems #261](https://www.erdosproblems.com/261)).

The memo’s unconditional statement that rationals satisfy a lower bound
\[
\limsup \frac{g_{n+1}-g_n}{\log_2 g_n}>1
\]
is too strong as written; in Borwein–Loring, the unconditional theorem is the logarithmic upper bound, whereas Proposition 6 is conditional on Conjecture 1 and concerns dyadic rationals ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

The heuristic suggestion that logarithmic-gap restrictions “naively yield only a countable family” should be removed or clearly labeled as speculation, because Borwein–Loring prove only a gap restriction, not any cardinality upper bound for rational representation spaces ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

The strongest safe formulation for the computational results is that every \(2\le n\le 10^4\) was verified by computation, not proved in general ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)).

## Strengthened propositions

**Proposition 1 (exact tail identity after a consecutive prefix).** Assume
\[
\frac{n}{2^n}=\sum_{i=1}^k\frac{a_i}{2^{a_i}},\qquad a_1<\cdots<a_k,
\]
and that \(a_i=n+i\) for \(1\le i\le k-1\). Then
\[
\frac{a_k}{2^{a_k}}=\frac{n+k+1-2^k}{2^{n+k-1}}.
\]
Equivalently, if \(d:=a_k-(n+k-1)\ge 1\), then
\[
(2^d-1)(n+k+1-2^k)=2^k+d-2.
\]

*Proof.* Subtract the forced prefix from the defining equation:
\[
\frac{a_k}{2^{a_k}}=\frac{n}{2^n}-\sum_{i=1}^{k-1}\frac{n+i}{2^{n+i}}.
\]
Now
\[
\sum_{i=1}^{k-1}\frac{n+i}{2^{n+i}}
=\frac1{2^n}\left(n\sum_{i=1}^{k-1}2^{-i}+\sum_{i=1}^{k-1}i2^{-i}\right).
\]
Using
\[
\sum_{i=1}^{k-1}2^{-i}=1-2^{-(k-1)},
\qquad
\sum_{i=1}^{k-1}\frac{i}{2^i}=2-\frac{k+1}{2^{k-1}},
\]
we obtain
\[
\sum_{i=1}^{k-1}\frac{n+i}{2^{n+i}}
=\frac1{2^n}\left(n-\frac{n}{2^{k-1}}+2-\frac{k+1}{2^{k-1}}\right).
\]
Hence
\[
\frac{a_k}{2^{a_k}}=\frac1{2^n}\left(\frac{n+k+1-2^k}{2^{k-1}}\right)=\frac{n+k+1-2^k}{2^{n+k-1}}.
\]
Writing \(a_k=n+k-1+d\) gives
\[
\frac{n+k-1+d}{2^{n+k-1+d}}=\frac{n+k+1-2^k}{2^{n+k-1}},
\]
which is equivalent to
\[
(2^d-1)(n+k+1-2^k)=2^k+d-2.
\]
This proves the claim.

**Proposition 2 (uniqueness in the forced-prefix range).** If a \(k\)-term solution exists and \(n\ge 2^k-k\), then necessarily
\[
n=2^{k+1}-k-2,
\qquad
a_i=n+i\quad (1\le i\le k).
\]
In particular, in the whole range \(n\ge 2^k-k\), the only possible \(k\)-term solution is the Borwein–Loring family ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

*Proof.* Since \(n\ge 2^k-k=2^{(k-1)+1}-(k-1)\), Theorem 2.1(ii) of Tengely–Ulas–Zygadło forces \(a_i=n+i\) for \(1\le i\le k-1\) ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)). By Proposition 1, if \(d=a_k-(n+k-1)\), then
\[
(2^d-1)B=2^k+d-2,
\qquad B:=n+k+1-2^k.
\]
Also, Theorem 2.1(i) gives \(n\le 2^{k+1}-k-2\), so
\[
1\le B\le 2^k-1.
\]
If \(d\ge 2\), then \(2^d-1\mid 2^k+d-2\). Let \(r\equiv k\pmod d\) with \(0\le r<d\). Since \(2^d-1\mid 2^k-2^r\), we also have
\[
2^d-1\mid 2^r+d-2.
\]
But for \(d\ge 2\),
\[
1\le 2^r+d-2\le 2^{d-1}+d-2<2^d-1,
\]
which is impossible. Therefore \(d=1\). Substituting \(d=1\) into \((2^d-1)B=2^k+d-2\) gives \(B=2^k-1\). Hence
\[
n=2^k+B-k-1=2^{k+1}-k-2,
\]
and then \(a_k=n+k\). Since already \(a_i=n+i\) for \(1\le i\le k-1\), the full solution is exactly consecutive.

This converse seems worth promoting into the canonical note: it shows that the Borwein–Loring family is not just one construction but the unique possibility once \(n\) enters the forced-prefix regime determined by Theorem 2.1(ii) ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

## Proof of solved part

**Theorem.** For every integer \(M\ge 3\), if \(n=2^M-M-1\), then
\[
\frac{n}{2^n}=\sum_{j=1}^{M-1}\frac{n+j}{2^{n+j}}.
\]
Hence there are infinitely many \(n\) for which the Erdős–Graham equation has a solution ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

*Proof.* Write
\[
\sum_{j=1}^{M-1}\frac{n+j}{2^{n+j}}
=\frac1{2^n}\sum_{j=1}^{M-1}\frac{n+j}{2^j}
=\frac1{2^n}\left(n\sum_{j=1}^{M-1}2^{-j}+\sum_{j=1}^{M-1}\frac{j}{2^j}\right).
\]
The two finite sums are elementary:
\[
\sum_{j=1}^{M-1}2^{-j}=1-2^{-(M-1)},
\qquad
\sum_{j=1}^{M-1}\frac{j}{2^j}=2-\frac{M+1}{2^{M-1}}.
\]
Therefore
\[
\sum_{j=1}^{M-1}\frac{n+j}{2^{n+j}}
=\frac1{2^n}\left(n\left(1-\frac1{2^{M-1}}\right)+2-\frac{M+1}{2^{M-1}}\right).
\]
Since \(n=2^M-M-1\), we have
\[
\frac{n}{2^{M-1}}=2-\frac{M+1}{2^{M-1}}.
\]
Substituting this identity into the previous line gives
\[
\sum_{j=1}^{M-1}\frac{n+j}{2^{n+j}}=\frac{n}{2^n}.
\]
The \(M-1\) integers \(n+1,n+2,\dots,n+M-1\) are distinct, so this is a valid solution for each \(M\ge 3\). As \(M\) varies, the corresponding \(n=2^M-M-1\) are all distinct, so infinitely many such \(n\) exist.

## Open questions

It remains open whether every positive integer \(n\) has a representation of the form
\[
\frac{n}{2^n}=\sum_{i=1}^k\frac{a_i}{2^{a_i}}
\]
with distinct positive integers \(a_i\) ([Erdős Problems #261](https://www.erdosproblems.com/261), [Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

It also remains open whether some rational \(x\) has at least \(2^{\aleph_0}\) representations of the form \(x=\sum a_i/2^{a_i}\) ([Erdős Problems #261](https://www.erdosproblems.com/261)).

Borwein–Loring Conjecture 1, which would force termination for all dyadic inputs in their greedy/base-change dynamics, is still open, and the repo should continue to treat any “all \(n\)” claim as conditional unless this conjecture is actually proved ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

Tengely–Ulas–Zygadło’s Conjectures 3.2, 3.3, and 3.7 also remain open, so none of the stronger asymptotic multiplicity claims should be upgraded beyond conjectural status ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)).

Unconditionally, the literature in hand proves only finite multiplicity phenomena for rationals (for example, at least nine representations for infinitely many rationals), not infinite or continuum multiplicity for any rational target ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

I did not find a fully checkable proof of any open part beyond the propositions written above, and nothing in the repo materials justifies claiming more ([Erdős Problems #261](https://www.erdosproblems.com/261), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf), [Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)).

## Verdict

The canonical note is broadly correct on status but would be materially improved by stating the exact Borwein–Loring identity and by emphasizing that the universal-solvability and rational-continuum questions are still open ([Erdős Problems #261](https://www.erdosproblems.com/261), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

The research memo contains several correct high-level conclusions, but it needs explicit correction on the solved-family formula, the historical framing of the rational questions, and the conditional status of the lower logarithmic-gap claim ([Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf), [Erdős Problems #261](https://www.erdosproblems.com/261)).

The strongest additional rigorous contribution from this referee pass is Proposition 2 above: once \(n\ge 2^k-k\), the only possible \(k\)-term solution is the Borwein–Loring family, so the “large-\(n\) for fixed \(k\)” zone is completely rigid ([Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)).

No open part is solved here, and no claim to solve an open part should be made on the basis of the present repo materials ([Erdős Problems #261](https://www.erdosproblems.com/261), [Borwein–Loring 1990](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf), [Tengely–Ulas–Zygadło 2020](https://arxiv.org/abs/2008.01501)).



### Reference: Lamport Proof Standards
How to Write a 21stCentury Proof
Leslie Lamport
23 November 2011
Minor change on 15 January 2012

---PAGE BREAK---

Abstract
A method of writing proofs is described that makes it harder to prove things
that are not true. The method, based on hierarchical structuring, is simple
and practical. The author's twenty years of experience writing such proofs
is discussed.

---PAGE BREAK---

Contents
1 Introduction 1
2 An Example 2
3 Hierarchical Structure 6
4 A Language for Structured Proofs 9
4.1 The Proof Steps of TLA+. . . . . . . . . . . . . . . . . . . . 9
4.2 Hierarchical Numbering . . . . . . . . . . . . . . . . . . . . . 13
4.3 Equational Proofs . . . . . . . . . . . . . . . . . . . . . . . . 14
4.4 Comments . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 14
4.5 Completely Formal Proofs . . . . . . . . . . . . . . . . . . . . 15
5 Experience 16
6 Objections to Structured Proof 18
7 Beginning 19
Acknowledgement 19
References 19
Appendix: A Formal Proof 21

---PAGE BREAK---

In addition to developing the students' intuition about the beau-
tiful concepts of analysis, it is surely equally important to per-
suade them that precision and rigor are neither deterrents to
intuition, nor ends in themselves, but the natural medium in
which to formulate and think about mathematical questions.
Michael Spivak, Calculus [7]
1 Introduction
Some 20 years ago, I published an article titled How to Write a Proof in a
festschrift in honor of the 60thbirthday of Richard Palais [5]. In celebration
of his 80thbirthday, I am describing here what I have learned since then
about writing proofs and explaining how to write them.
As I observed in the earlier article, mathematical notation has changed
considerably in the last few centuries. Mathematicians no longer write for-
mulas as prose, but use symbolic notation such as ei+1 = 0 . On the
other hand, proofs are still written in prose pretty much the way they were
in the 17thcentury. The proofs in Newton's Principia seem quite modern.
This has two consequences: proofs are unnecessarily hard to understand,
and they encourage sloppiness that leads to errors.
Making proofs easier to understand is easy. It requires only the simple
application of two principles: structure and naming. When one reads a
sentence in a prose proof, it is often unclear whether the sentence is asserting
a new fact or justifying a previous assertion; and if it asserts a new fact, one
has to read further to see if that fact is supposed to be obviously true or is
about to be proved. Adding structure makes it clear what the function of
each assertion is. If an assertion follows from previously stated facts, in a
prose proof it is often unclear what those facts are. Naming all facts makes
it easy to tell the reader exactly which ones are being used.
Introducing structure has another important benet. When writing a
proof, we are continually deciding how detailed an explanation to provide
the reader. Additional explanation helps the reader understand what is
being shown at that point in the proof. However, in a prose proof, the
additional length makes it harder to follow the logic of the complete proof.
Proper structuring allows us to add as much detailed explanation as we like
without obscuring the larger picture.
Eliminating errors from proofs is not as easy. It takes precision and
rigor, which require work. Structuring proofs makes it possible to avoid
errors; hard work is needed to make it probable.
1

---PAGE BREAK---

One mistake I made in the earlier article was to advocate making proofs
both easier to read and more rigorous. Learning both a new way to write
proofs and how to be more precise and rigorous was too high a barrier
for most mathematicians. I try here to separate the two goals. I hope
that structuring proofs to be easier to read will make mathematicians more
aware of how sloppy their proofs are and encourage greater precision and
rigor. But the important goal is to stop writing 17thcentury prose proofs
in the 21stcentury.
Another mistake I made was giving the impression that I know the best
way of writing proofs. I claim to have a better way to write proofs than
mathematicians now use. In the 21stcentury, it is not hard to improve on
17thcentury proofs. What I describe here is what I have learned in over 20
years of writing structured proofs. I am sure my way of writing proofs can
be improved, and I encourage mathematicians to improve it. They will not
do it by remaining stuck in the 17thcentury.
The way I now write proofs has proted by my recent experience design-
ing and using a formal language for machine-checked proofs. Mathemati-
cians will not write completely formal proofs in the next 20 years. However,
learning how to write a formal proof can teach how to write ordinary, in-
formal ones. Formal proofs are therefore brie
y discussed in Section 4, and
the appendix contains a formal, machine-checked proof of the example in-
troduced in Section 2.
I am writing this at the end of an era. For millenia, mathematics has
been recorded on the processed remains of dead plants and animals. By the
end of the 21stcentury, mathematical books and articles will be read almost
exclusively on electronic devices|or perhaps using even more advanced tech-
nology. This will enable the use of hypertext, which is the natural medium
for structured proofs. However, in the next decade or two, mathematics
will still be printed on paper or disseminated as static electronic images of
printed pages. I therefore concentrate on how to write proofs as conventional
printed text, with only brief mention of hypertext.
2 An Example
To illustrate how to structure a proof, let us convert a simple prose proof into
a structured one that is easier to read. The example I have chosen is adapted
from the proof of a corollary to the Mean Value Theorem from Spivak's Cal-
culus [7, page 170]; it is shown in Figure 1. (The original corollary covered
both the case of increasing and decreasing functions, but Spivak proved only
2

---PAGE BREAK---

Corollary Iff0(x)>0 for all xin an interval, then fis increasing on the
interval.
Proof Letaand bbe two points in the interval with a<b. Then there
is some xin (a;b) with
f0(x) =f(b) f(a)
b a
But f0(x)>0 for all xin (a;b), so
f(b) f(a)
b a>0:
Since b a>0 it follows that f(b)>f(a).
Figure 1: Spivak's corollary and proof.
the increasing case; that proof is copied verbatim.) For compactness, I refer
to the corollary and proof as Spivak's.
I chose this proof because it is short and simple. I would not normally
structure such a simple four-sentence proof because the mathematically so-
phisticated readers of my papers would have no trouble understanding it.
However, Spivak was writing for rst-year calculus students. Moreover, see-
ing that even this simple proof is not so easy to understand should make it
clear that structuring is needed for more complicated proofs.
We structure this proof as a sequence of named statements, each with a
proof, and we adopt the conventional approach of using sequential numbers
as statement names. The rst numbered statement is the rst sentence of
the prose proof:
1. Let aand bbe two points in the interval with a<b.
When we choose something in a proof, we have to prove that it exists. The
proof of this statement should therefore prove the existence of points aand
bin the interval with a<b. However, this can't be proved. The corollary
assumes an interval, but it doesn't assume that the interval contains two
dierent points. The book's denition of an interval allows a single point
and the empty set as intervals. We can't prove that the interval contains
two distinct points because it needn't.
A mathematician, examining the entire proof, will realize that we don't
really have to prove that the interval contains two distinct points. However,
this is not obvious to a beginning calculus student. A proof is not easy
3

---PAGE BREAK---

to understand if we must read the entire proof to understand why its rst
sentence is justied. Let us just note this problem for now; we'll x it later.
The second statement of the structured proof comes from the second
sentence of the prose proof:
2. There is some xin (a;b) with f0(x) =f(b) f(a)
b a.
Spivak gives no justication for this assertion; the \Then" that begins the
sentence alerts readers that it follows from facts that preceded it. The
reader must deduce that those facts are: aand bare in the interval, f
is dierentiable on the interval, and the Mean Value Theorem. Instead of
forcing the reader to deduce them, we make the proof easier to understand
by stating these facts in the following proof of the statement:
Proof : By 1, the corollary's hypothesis, and the Mean Value Theo-
rem.
The prose proof's third sentence, \But f0(x)>0 . . . " asserts two facts, so
let's turn them into steps 3 and 4 of the structured proof. The nal sentence
could also be viewed as two statements, but I nd it more natural to turn it
into the assertion f(b)>f(a) and its proof. Adding these statements and
their proofs, we obtain the simple structured proof of Figure 2.
Examine the structured version. Except for the b a>0 in the proof of
step 5, all the explanation in the steps' proofs is missing from the original.
Adding that explanation makes the proof easier to understand. It might
seem excessive to a mathematician, who can easily ll in those missing jus-
tications. However, a web search reveals that Spivak's text, while highly
regarded for its rigor, is considered very dicult for most students. Those
students would appreciate the additional explanation.
Adding the explanations missing from Spivak's proof does make the
structured proof somewhat longer, occupying about 40% more vertical space
in the typeset version I am now viewing. However, the extra length does
not obscure the proof's structure. It is easy to ignore the subproofs and
read just the ve steps. I nd the structure more apparent in the rewritten
version than in the original, and I 

### Specific Goal
The referee enhancement derives an exact identity when the first k-1
terms are consecutive (a_i = n+i for 1≤i≤k-1).

Extend this to the case where we have r trailing terms that may not
be consecutive. Specifically, derive the exact equation when:
- a_i = n+i for 1 ≤ i ≤ k-r (forced prefix)
- a_{k-r+1}, ..., a_k are arbitrary with gaps

### Your Task
1. Derive the generalized tail identity
2. Use it to classify solutions for k=9, k=10
3. Compare with Tengely-Ulas-Zygadlo's forced-prefix theorem

### Output Format
Follow Lamport's structured proof style with hierarchical assertions.

---

## Important
- Follow Lamport's structured proof style
- Use hierarchical assertions with explicit naming
- Cite previous results explicitly
- If you find a counterexample, describe it precisely
- Output your final result in structured format
