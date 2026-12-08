# Kousek Question 1.8 reduced to odd-order doubling

**Written partial answer.** Let \(G\) be countably infinite abelian with \(r=|G[2]|\) and \(\ell=[G:2G]\) finite. For every Følner sequence \(\Phi\), [Kousek's Question 1.8](https://arxiv.org/html/2607.18132v2) asks for a subsequence \(\Psi\) and a set \(A\) with no \(t+B+B\) for infinite \(B\), and with \(d_\Psi(A)+d_{\Psi/2}(A)=1\).

The [unequal case](DOUBLING-CONTRACTION.md) and the proof below reduce the general question to **torsion groups killed by \(2^j-1\) for some odd \(j\)**, up to passage to a finite quotient. In particular, the answer is affirmative for every group of unbounded exponent (this includes every group with an element of infinite order). This also covers many bounded-exponent groups, e.g. the direct sum of countably many copies of \(\mathbb F_3\). It does not settle the direct sum of copies of \(\mathbb F_7\).

## 1. Reusable transfer

Put \(U_n=\Phi_n\cup D^{-1}\Phi_n\) with \(D(x)=2x\), and use normalized weights
\[
 w_n(S)=\frac{|S\cap\Phi_n|}{|\Phi_n|}
       +\frac{|S\cap D^{-1}\Phi_n|}{|D^{-1}\Phi_n|}.
\]
By finite-kernel counting and equidistribution over \(G/2G\), the denominators are comparable, \(U_n\) is asymptotically invariant under every fixed translation on the scale \(|\Phi_n|\), and \(|U_n|=O(|\Phi_n|)\). A subgroup of infinite index has density zero along each of the two Følner sequences: use any fixed number of disjoint translates and then let that number grow. This holds for a finite union of its cosets as well.

It suffices to find \(F_n\subset U_n\) with \(F_n\cap D^{-1}F_n=\varnothing\), \(w_n(F_n)\ge1-o(1)\), and translation boundary \(o(|\Phi_n|)\) for all fixed translations. Indeed, weight gives \(|F_n|\gg|\Phi_n|\), so \(F_n\) is Følner. [Charamaras–Kousek–Mountakis–Radić, Proposition 5.4](https://arxiv.org/html/2504.08649v2) applies to this sequence, since \(2G\) is infinite and the doubling overlap is zero. It gives \(A\) with upper density one along \(F_n\) and no translated infinite sumset. On the witnessing subsequence \(F_n\setminus A\) has weight \(o(1)\); pass to a further common subsequence on which both component densities of \(A\) exist. The sum is at least one and, by Kousek's Theorem 1.1(1), cannot exceed one.

A finite-kernel quotient \(\pi:G\to Q\) also transfers a positive answer from \(Q\) directly. For \(K=\ker\pi\), enlarge \(\Phi_n\) to \(\Phi_n+K\), changing only \(o(|\Phi_n|)\) points by the Følner property. The projected sequence \(\pi\Phi_n\) is Følner by counting full fibers of the enlarged sequence. Its pullback is that enlarged sequence, and the pullback of its doubling preimage is the doubling preimage of the enlarged sequence. Taking doubling preimages changes at most \(r\) times the original number of exceptional points. Densities for the pulled-back \(A\) therefore have exactly the two quotient limits. Any infinite set projects to an infinite set, so the sumset exclusion pulls back.

## 2. Prüfer quotient parity

Suppose \(G\) surjects onto the Prüfer 2-group \(P=\mathbb Z[1/2]/\mathbb Z\) via \(\pi\). For \(\pi(x)\ne0\), colour \(x\) by the parity of the integer \(v(x)\) for which \(\pi(x)\) has order \(2^{v(x)}\). When both \(x\) and \(2x\) are coloured, their parities differ. If \(v(x)\) exceeds the order exponent of \(\pi(g)\), then \(v(x+g)=v(x)\): a sum of elements of unequal 2-power order has the larger order. For a fixed \(g\) the exceptional set is contained in the inverse image of the finite subgroup of \(P\) killed by a fixed power of 2, which is an infinite-index subgroup of \(G\). Also \(\ker\pi\) has infinite index. Intersect the two colours with \(U_n\); both have small translation boundaries, and their total weight tends to two. Use the heavier one in Section 1.

Write \(T=G[2^\infty]\). If \(T\) is infinite, \(G\) has such a quotient: each \(G[2^a]\) is finite, of size at most \(r^a\). There are therefore elements of arbitrarily large 2-power order, and the finitely branching tree of chains of successive doublings down to zero has an infinite branch (restricted at depth \(a\) to elements of exact order \(2^a\)). This branch generates a copy of \(P\). Extend the isomorphism of this subgroup to \(P\) to a homomorphism on all of \(G\), using divisibility of the target. To see the extension directly, adjoin elements one at a time in a countable enumeration. If the new element \(x\) has some positive multiple in the old subgroup, choose the least such multiple \(m\), and choose a value for \(x\) whose \(m\)-fold multiple is the value already assigned to \(mx\). Divisibility guarantees a choice. If there is no such multiple, choose a value freely. These extensions preserve surjectivity.

If \(T\) is finite and \(r=\ell\), the quotient \(H=G/T\) has bijective doubling. It is injective because \(2x\in T\) implies \(x\in T\). It is surjective because \(T/2T\to G/2G\) is injective by the same observation and \(|T/2T|=|T[2]|=r=\ell\). If \(H\) has an infinite-order element, its iterated unique halves generate a copy of \(\mathbb Z[1/2]\). The quotient map of that copy onto \(P\) extends as above, then compose with \(G\to H\). This proves the assertion for all nontorsion groups in the balanced case.

## 3. Cancel the long odd cycles in odd torsion

By the finite quotient transfer we can now work in a torsion group \(H\) of odd order elementwise (and hence with bijective doubling). Suppose \((2^j-1)H\) is infinite for every positive odd \(j\). For each fixed finite subgroup \(L\le H\), doubling induces a permutation of \(H/L\). The set of \(x\) whose image has period dividing \(j\) lies in the subgroup \(\{x:(2^j-1)x\in L\}\); this has infinite index because the image of \(2^j-1\) is infinite and \(L\) is finite. Thus, for fixed \(L\) and positive integer \(K\), the cosets in odd cycles of length at most \(K\) contribute weight \(o(1)\).

Assign each coset of \(L\) the sum of the \(w_n\)-weights of its elements. Colour the even cycles and bi-infinite orbits alternately. In each odd cycle of length \(m>K\), delete a coset of minimum weight and then colour the remaining path alternately. The total lost weight from long cycles is at most \(2/(K+1)\), no matter how uneven the weights are. The two resulting subsets of \(U_n\) have no internal doubling edges. Before intersection with \(U_n\) the colours are exactly \(L\)-invariant, so after intersection their translation boundary for a translation in \(L\) is bounded by that of \(U_n\).

Exhaust \(H\) by increasing finite subgroups \(L_k\) (a finitely generated torsion abelian group is finite). Set \(K=k\) and let \(k\) grow sufficiently slowly along the sequence that the total short-cycle weight tends to zero. The heavier colour satisfies Section 1, because any given translation eventually belongs to \(L_k\).

An odd torsion group of unbounded exponent satisfies the infinite-image hypothesis: if \((2^j-1)H\) were finite of exponent \(m\), then \(m(2^j-1)H=0\). If the infinite-image hypothesis fails, quotient out the finite subgroup \((2^j-1)H\) for one odd \(j\) witnessing failure. The quotient is killed by \(2^j-1\); the finite quotient transfer supplies the stated reduction.

## 4. Exact barrier to the parity method on the first unresolved example

For \(H=\bigoplus_{\mathbb N}\mathbb F_7\) and windows \(\Phi_n=\mathbb F_7^n\), the equation \(2^3=1\bmod 7\) gives cycles of exactly three on every nonzero vector. Each \(\Phi_n\) equals its own doubling preimage. A set \(F_n\subset\Phi_n\) with zero doubling overlap contains at most one point per three-cycle and cannot contain zero; its maximum weight is \(2(7^n-1)/(3\cdot7^n)\), tending to \(2/3\), not one. This is tight for zero-overlap selection. It is **not** a stronger density theorem for unrestricted \(A\) without \(B+B\), and not a negative answer to Question 1.8.

## Reproducibility and scope

Run the companion `node balanced_doubling_replay.mjs` from this directory for exact finite checks of the two colour mechanisms and the \(\mathbb F_7\) barrier. The Følner and group-theoretic arguments are written proofs, not verified in Lean or independently refereed. On this pass, exact all-state GitHub searches for `2607.18132` and `Kousek sumsets` in Formal Conjectures found no matching PR; absence outside the indexed search is not claimed. The source paper gives arbitrary sequences of intervals in \(\mathbb Z\) in Proposition 1.9 and specially selected Følner sequences for general groups in Theorem 1.7. No priority claim.
