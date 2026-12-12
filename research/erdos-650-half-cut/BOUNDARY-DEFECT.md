# Thirteen strides with both cut points occupied

**Theorem in Lean.** Fix \(1\le x\) real, \(N\ge1\) integral and at most thirteen different strides \(1\le a\le N\). Suppose that each of the integers \(\lfloor x\rfloor+N,\lfloor x\rfloor+2N\) is divisible by at least one stride. Then every stride has a distinct multiple in the open interval \((x,x+3N)\). The two witnesses can be different. In particular this includes \(N\in A,\ N\mid\lfloor x\rfloor\).

The stronger inner-window theorem Erdos650Thirteen.matching_two_cuts allows any integers \(D\ge\max A,\ k\ge\lfloor x\rfloor\) with \(k+3D\le\lfloor x\rfloor+3N\), provided \(k+D,k+2D\) are both occupied. Its aligned corollary is matching_aligned. All hypotheses refer to the original strides.

## Why equality is impossible

Work in the integer subwindow of width \(3D\), with cuts \(X=k+D,\ Y=k+2D\). Write \(L,B,R\) for the three **strict** bands of neighboring marks. Neither cut belongs to a strict band. Put \(T=A\setminus\{D\}\).

The parent charge injects one missing cell per left mark into the complement of the first crossing image in \(L\times(\{X\}\cup B)\). Its size bound is \(|T|\le|L||B|\), with the reflected bound \(|T|\le|B||R|\). The new argument uses equality. At equality the charge is onto, so every missing pair \((u,v)\) with \(v\in B\) has \(u=\min L\) and a witness \(t\in L\) with \(t+v=2X\).

Suppose two different marks lie in the upper half of \(B\), midpoint included. If any crossing to either mark is missing, its witness \(t\) is at distance at least \(D\) from **every** upper-half mark. Hence the pairs from \(t\) to both marks are missing, since strides in \(T\) are strictly smaller than \(D\). Apply the equality statement once more to each such hole. Each reflected witness itself has a missing crossing, so each must be \(\min L\). The two marks would coincide.

Thus every crossing into both upper marks is present. Each successive multiple \(2v-u\) belongs to \(R\). If \(|R|\le |L|\), reflection maps \(L\) onto \(R\) for each of the two middle marks. The largest image \(2v-\min L\) determines \(v\) uniquely, another contradiction. The transposed argument handles the lower half at the second cut. The abstract lemma is far_half_collapse.

A deficient neighborhood through thirteen with both cuts present must contain \(D\) and have strict counts \((2,6,2)\) or \((3,4,3)\). Both bounds are equalities and the outer counts agree. Each half thus has at most one mark, contradicting \(|B|\ge4\). This eliminates both cases without any alignment assumption. The previous boundary source needed repairs for Lean imports, type inference, natural divisibility and reduction of projections.

## Exact remaining wall

The two-cut hypothesis is used only on the whole set. The proof of hall_of_total applies the existing integer theorem through twelve to every smaller Hall subset. It never assumes that such a subset inherits the cut points.

Erdos650Thirteen.fScale_thirteen_iff proves an equivalence. The equality \(f_3(13)=13\) holds if and only if the following assertion holds for every integer \(k\ge1\), set \(A\) of size thirteen and \(D=\max A\), all strides positive.

* If \(D\nmid k\) and at least one of \(k+D,k+2D\) is divisible by no stride in \(A\), then the union of multiples strictly between \(k\) and \(k+3D\) contains at least thirteen integers.

The reverse implication shortens the interval to the actual maximum. The forward implication takes an integral start in the full real statement. The residual implication is open here. For example \(k=1,D=39,A=\{27,\ldots,39\}\) misses both cuts and still has a matching. A missing cut alone is no falsifier.

## Reproduction and credit

This extends [Lab #130 at 03132e6](https://github.com/Svyable/unsolved-math-lab/tree/03132e6ff769d37ecd96d98b6801f80e8ad65cc6/research/erdos-650-half-cut). The original [FC #650](https://github.com/google-deepmind/formal-conjectures/blob/89c8d112e9548c3509a3397cba0e047832052ebc/FormalConjectures/ErdosProblems/650.lean) uses length two. No claim of priority or a complete solution at thirteen.

Use Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and LEAN_PATH from the pinned boundary workflow. Run `bash research/erdos-650-half-cut/check_thirteen.sh`. It rebuilds the three files twice, audits 34 named declarations and runs the integer controls twice. The tests include 57,348 small windows, 13-stride augmenting-path replays, absent cuts and the sharp boundary case. There is no solver premise.
