# Eighteen distinct multiples in an open four-length window

## Exact scope and current status

**Written theorem; Lean candidate awaiting exact-head verification.** For every natural \(m\le18\), \(f_4(m)=m\). For every natural \(N\), every finite \(A\subseteq\{1,\ldots,N\}\) of size \(m\), and every real \(x\ge1\), there are distinct natural multiples representing every member of \(A\) strictly inside \((x,x+4N)\). The statement includes \(m=0\) and allows the maximal stride \(N\).

The exact Lean declaration is `Erdos650FourCut.fScale_four_of_le_eighteen`; `fScale_four_eighteen` is its \(m=18\) specialization. The definitions `HasMatching` and `fScale` reproduce the same-repository #99 definitions at `4911121d8841980d9af4215ecae12a4990db9c3b`. The code proves the integer Hall condition and the all-real floor transport; these are not hypotheses of the exported statement.

This finishes the four-length specialization of the **written** multicut argument in [#114](https://github.com/Svyable/unsolved-math-lab/pull/114), based at `c44a36bea3912f48097801833d473a75d695da15`. It is a different interval factor from the requested three-length target. The existing [#130](https://github.com/Svyable/unsolved-math-lab/pull/130) already has an exact-head green theorem \(f_3(m)=m\) through twelve at `2b6d02a1108ce898a26bfc9c0df38b37adc6b898`; that certificate is not inherited by this file.

## Why two disjoint cuts suffice

For an arbitrary Hall subset \(S\), let \(s=|S|\le18\). In the integer window \((k,k+4N)\), partition its full divisibility neighborhood into four consecutive blocks, with counts \(a,b,c,d\). The first three blocks include their right endpoint; the final block excludes its right endpoint.

A stride \(q\in S\) has consecutive multiples on opposite sides of the first cut \(k+N\). Their difference is \(q\), so these pairs inject into the first two blocks. This proves \(s\le ab\).

At the third cut \(k+3N\), the same construction works inside the open window for every \(q<N\). Only the unique possible input \(q=N\) is discarded. Thus \(s\le cd+1\). The endpoint control \(N=k=5\) has only the multiples \(10,15,20\); the next multiple \(25\) is excluded, so replacing this inequality by \(s\le cd\) would be false.

The scalar lemma `four_profile` proves
\[
s\le18,\quad s\le ab,\quad s\le cd+1
\quad\Longrightarrow\quad
s\le a+b+c+d.
\]
At \(s=18\), integer-rounded AM–GM gives \(a+b\ge9\) and \(c+d\ge9\). For \(s\le17\), suppose \(g=a+b+c+d<s\), so \(g\le16\). Put \(u=a+b\) and \(v=c+d\). We have
\[
u^2\ge4s,\qquad v^2\ge4(s-1),\qquad uv\ge4(s-1).
\]
The last inequality follows by comparing \(u\) with \(v\) and using the square of the smaller one. Therefore
\[
g^2\ge16s-12,\qquad
g^2\le16g\le16s-16,
\]
a contradiction. Hall supplies a matching of the whole set.

For real \(x\), choose \(k=\lfloor x\rfloor\). Every integer \(b\) with \(k<b<k+4N\) satisfies \(x<b<x+4N\), including integer \(x\). An injection into \(A\) gives the matching upper bound, hence equality for \(f_4\).

## Exact wall and provenance

The profile \((a,b,c,d)=(4,5,4,5)\) satisfies all adjacent cut capacities for \(s=19\) while having only eighteen marks. This is a **relaxed occupancy obstruction**, not an arithmetic counterexample. This method alone therefore does not prove \(f_4(19)=19\).

The Hall carriers and real transport are adapted from our #99 and #130 sources. The compact scalar proof above extends the #114 eighteen-cut calculation to every Hall subset size. No external proof code was copied. AI-assisted.

A bounded duplicate check on December 12, 2026 inspected [van Doorn–Li–Tang, arXiv:2603.28636v1](https://arxiv.org/html/2603.28636v1). That paper resolves the original factor \(2\), extends the same formula to factors below \(3\), and separately discusses the regime \(c\ge3\). The searches did not identify this exact \(f_4(18)\) statement. This is not evidence sufficient for a historical novelty claim; it is a formalization of the existing written result in #114. No registry, upstream, or merge action accompanies this draft.

## Reproduction and evidence

Use Lean **4.33.1** and Mathlib **0df444a360eaa60ab8c11dca51a86af692955474**. Set `LEAN_PATH` to the pinned Mathlib and package build directories, then run:

```sh
python3 research/erdos-650-four-cut/check.py
python3 -O research/erdos-650-four-cut/check.py
python3 research/erdos-650-four-cut/verify.py
```

The checker exercises the exact two-cut inequalities, actual maximum matchings, maximal strides, strict endpoints, the empty set, noninteger starts, and the nineteen-point occupancy wall. It does not prove the theorem.

The verification script compiles two fresh copies with warnings as errors and audits all eight named declarations against the standard axiom set `propext`, `Classical.choice`, `Quot.sound`. It also rejects proof escapes. The workflow checks the exact PR head.

At initial commit, the local executor disconnected during replay; no local kernel success or green CI is claimed for this new module. The dedicated workflow result must be read at the actual head before promoting the candidate.
