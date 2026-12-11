# Singer's two endpoint strips cannot both concentrate

The [multiscale experiments in Lab #29](https://github.com/Svyable/unsolved-math-lab/pull/29) left a specific question: can changing a Singer multiplier or cut pack both boundary atoms of the smoothing inverse into strips of width \(o(N^{3/4})\)? **No.** In fact, if the core is a Singer perfect difference set, any proposed near-extremal completion must place at least \((\sqrt2-1-o(1))N^{1/4}\) new points in the two short endpoint strips. This lower bound concerns additions to that fixed core, even allowing deletions. It does not exclude other constructions.

## Exact circular variance

Let \(D\subset\mathbb Z/v\mathbb Z\) have \(k\) elements and unique nonzero ordered differences. For \(1\le H\le v\), write \(R_x=|D\cap[x,x+H-1]|\), using circular intervals. The mean over all starts is \(kH/v\). Each ordered pair of distinct positions in the length-\(H\) interval has at most one realization in \(D\), so
\[
 \sum_x R_x^2\le kH+H(H-1).
\]
This is equality for a perfect difference set, and hence
\[
 \sum_x(R_x-kH/v)^2
 \le H(k-1)+H^2(1-k^2/v).
\]
For Singer parameters \(v=q^2+q+1,\ k=q+1\), the right side is exactly \(qH(1-H/v)\). The statement is invariant under all automorphisms and translations of \(D\).

If a circular interval of length \(w\le H\) contains at least \(m\) points of \(D\), at least \(H-w+1\) larger intervals of length \(H\) contain it (this lower count remains true for \(H=v\)). Consequently
\[
  (H-w+1)(m-kH/v)_+^2\le qH(1-H/v)
\]
for a Singer difference set. For \(w=o(v^{3/4})\), choose \(w\ll H\ll v^{3/4}\), with \(H\to\infty\). The mean is \(o(v^{1/4})\) and \(H-w+1\sim H\), proving the uniform ceiling \((1+o(1))v^{1/4}\) on every such cluster. More generally, the same ceiling follows from the variance inequality whenever the modular Sidon core has \(k=\sqrt v+O(v^{1/4})\).

## Why the two ends count together

Cut the circle into \([1,v]\). The first \(w_L\) sites and the last \(w_R\) sites are consecutive around the cut: they form **one** circular interval of length \(w_L+w_R\). In the [boundary inverse](BOUNDARY-RENEWAL-INVERSE.md), near equality in the upper bound forces \((1/\sqrt2+o(1))v^{1/4}\) points on each of these two strips for suitably chosen widths \(o(v^{3/4})\). Together they require \((\sqrt2+o(1))v^{1/4}\) points, but the union contains at most \((1+o(1))v^{1/4}\) points of the Singer core. Removing arbitrary points of the core cannot raise this number.

There is also an explicit scale lower bound. If a cut Singer set is required to supply \((\sqrt2-o(1))v^{1/4}\) points between its two strips, take \(H=\lfloor v^{3/4}/4\rfloor\) above. Either \(w_L+w_R>H\), or the exact variance inequality gives
\[
 \liminf_{v\to\infty}\frac{w_L+w_R}{v^{3/4}}
 \ \ge\ \frac14\left(1-(\sqrt2-1/4)^{-2}\right)>0 .
\]
This is a lower bound, not a sharp constant. The geometry that matters is the topology of the cut: two separated endpoint masses in the interval are a single cluster on the circle.

Run `node research/sidon-three-defect/singer-strip.mjs` for exact perfect-difference, variance, and window-inclusion tests on three Singer fixtures and every unit multiplier. The general proof is written, not Lean-certified. The new restriction closes the pure-Singer strip question, not the larger question of adding enough points to the same core while preserving Sidon, or lowering the interval coefficient.
