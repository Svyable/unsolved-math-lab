# near_linear_irrationality

## Description
Prove irrationality for near-linear growth sequences

## Target Problem
260

## Success Criteria
- Analyze a_n = floor(n log n)
- Analyze a_n = floor(n log log n)

---

## Your Task

## Task: Analyze near-linear families for Problem 260

You are working on Erdős Problem 260.

### Context
=== ../../docs/problems/erdos-260.md ===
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
These are the "honest frontier" families that satisfy a_n/n → ∞
with weakest possible superlinearity.

### Your Task
1. Compute growth rates: a_n = floor(n log n), floor(n log log n)
2. Check if current theorems apply (super-log-gap criterion, Kaneko-Suzuki-Tachiya)
3. Try to extend the current criteria to handle these cases
4. Record what new condition would be needed

### Output Format
Structured analysis with named propositions.

---

## Important
- Follow Lamport's structured proof style
- Use hierarchical assertions with explicit naming
- Cite previous results explicitly
- If you find a counterexample, describe it precisely
- Output your final result in structured format
