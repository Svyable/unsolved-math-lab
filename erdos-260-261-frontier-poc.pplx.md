# Erdős 260 and 261 frontier proof-of-concept

## Overview
This note records the first two-problem pass of the lab pipeline on Erdős Problems 260 and 261. The goal was not to force a fake breakthrough, but to see whether one coordinated pass could recover exact statements, separate solved from unsolved subclaims, identify where modern tools actually bite, and leave behind reusable research artifacts. The result is a strong yes on process, and a mixed but mathematically honest status on settlement. ([Erdős Problems #260](https://www.erdosproblems.com/260)) ([Erdős Problems #261](https://www.erdosproblems.com/261))

## Outcome snapshot
| Problem | Core object | What this pass established | Current status |
| ------- | ----------- | -------------------------- | -------------- |
| 260 | \(\sum a_n / 2^{a_n}\) under \(a_n/n\to\infty\) | Exact statement recovered, known theorems isolated, modern nearby tools checked, no full solution found | Open ([LaTeX source for #260](https://www.erdosproblems.com/latex/260)) |
| 261 | representations of \(n/2^n\) as \(\sum a_k/2^{a_k}\) | Question A confirmed solved, Questions B and C isolated as the live frontier | Partially solved ([Erdős Problems #261](https://www.erdosproblems.com/261)) ([Borwein–Loring 1990 PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)) ([arXiv:2008.01501](https://arxiv.org/abs/2008.01501)) |

## Problem 260
The canonical problem asks whether every increasing sequence with \(a_n/n\to\infty\) must make \(\sum a_n/2^{a_n}\) irrational. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

The best classical theorem remains Erdős’s 1981 result under stronger hypotheses, namely either diverging consecutive gaps or the density lower bound \(a_n\gg n\sqrt{\log n\log\log n}\). ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

The frontier fact that matters most is negative knowledge: after checking the nearby literature, no post-1981 paper located in this pass settles the full \(a_n/n\to\infty\) problem. Recent work by Kovač–Tao, Kaneko–Suzuki–Tachiya, and Barreto–Kang–Kim–Kovač–Zhang solves adjacent irrationality problems or requires hypotheses that remain stronger than the one in Problem 260. ([arXiv:2406.17593](https://arxiv.org/pdf/2406.17593)) ([arXiv:2601.20743](https://arxiv.org/abs/2601.20743)) ([arXiv:2601.21442](https://arxiv.org/abs/2601.21442))

The main conceptual obstruction is that zero density of the support is much weaker than eventually large gaps, so the standard truncation-and-tail contradiction can fail to find a point where the tail is forced below 1 after clearing denominators. ([Erdős 1988 survey](https://www.renyi.hu/~p_erdos/1988-22.pdf))

The cleanest research takeaway is that Problem 260 should be treated as an anti-conspiracy irrationality problem: one must either extract enough sparse-support rigidity from \(a_n/n\to\infty\), or explicitly build a rational counterexample with engineered cancellation. ([Erdős Problems Blog](https://www.erdosproblems.com/forum/thread/blog:4)) ([LaTeX source for #260](https://www.erdosproblems.com/latex/260))

## Problem 261
Problem 261 is not monolithic. It contains a solved existence question, a still-open universal solvability question, and a still-open extremal multiplicity question for rational targets. ([Erdős Problems #261](https://www.erdosproblems.com/261))

The first question already has a theorem-level yes answer. Borwein and Loring proved that for every \(M>2\), the choice \(n=2^M-M-1\) yields a valid finite representation, so infinitely many such \(n\) exist. ([Borwein–Loring 1990 PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

The modern structure theorem is due to Tengely, Ulas, and Zygadło, who proved finiteness for fixed \(k\), bounded \(n\) in terms of \(k\), completely enumerated all solutions for \(k\le 8\), and verified by computation that every \(n\le 10^4\) works. ([arXiv:2008.01501](https://arxiv.org/abs/2008.01501))

What remains hard is that the putative proof for all \(n\) is tied to termination of the Borwein–Loring greedy dynamics, while the rational uncountable-representation question is constrained by logarithmic gap laws that sharply distinguish the rational and irrational worlds. ([Borwein–Loring 1990 PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf)) ([arXiv:2008.01501](https://arxiv.org/abs/2008.01501))

## Joint insight
The two problems are dual in a useful sense. Problem 260 asks whether sparse support prevents rational collapse, while Problem 261 asks when a rational target can still admit structured sparse expansions. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260)) ([Erdős Problems #261](https://www.erdosproblems.com/261))

That makes them an unusually good paired benchmark for the lab. One problem is an irrationality barrier problem and the other is a representation-construction problem, but both live on the same terrain of weighted binary expansions. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260)) ([Borwein–Loring 1990 PDF](http://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf))

A plausible research program is to build a single language for both:
- support counting function
- cumulative weight function
- gap-growth profile
- rewrite identities in weighted binary expansions
- rationality obstruction lemmas

If that language matures, it could produce either a new irrationality criterion broad enough to attack 260, or a representation-dynamics theorem broad enough to push 261 beyond the current \(10^4\) computational frontier. ([arXiv:2601.20743](https://arxiv.org/abs/2601.20743)) ([arXiv:2008.01501](https://arxiv.org/abs/2008.01501))

## What the pipeline proved
This pass did not honestly settle Problem 260, and it did not honestly settle the open parts of Problem 261. ([LaTeX source for #260](https://www.erdosproblems.com/latex/260)) ([Erdős Problems #261](https://www.erdosproblems.com/261))

It did settle a different question that matters for a frontier-math lab: whether a single coordinated pass can recover exact statements, reject fake closure, identify the real theorem frontier, and leave behind reusable files for the next iteration. On that standard, the proof of concept succeeded. ([Erdős Problems #260](https://www.erdosproblems.com/260)) ([Erdős Problems #261](https://www.erdosproblems.com/261))

## Next move
The strongest next move is a hybrid of theory and search:
- formalize the Borwein–Loring identity family and greedy dynamics for 261
- build a large-range solver and counterexample hunter for 261
- test weighted sparse-support obstruction lemmas on model families for 260 such as polynomial, near-polynomial, and block-sparse sequences
- promote the best results into a polished site page modeled on the 460 exposition target

The repo now has enough structure to support that next phase cleanly. ([GitHub repo](https://github.com/Svyable/unsolved-math-lab))
