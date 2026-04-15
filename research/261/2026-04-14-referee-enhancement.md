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
