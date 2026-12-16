# Microscopic Sidon endpoint packing

The [published Conjectures.io proof](https://conjectures.io/results/b03bcd66-f923-4d67-a866-76f87400bb8c/solution) is for the universal largest-Sidon-subset asymptotic in arbitrary finite real sets. That extraction statement has no prescribed seed, imposes no avoidance of the seed's difference set, and has no second-order error at the \(N^{1/4}\) scale. It does not settle the interval extremal coefficient or show that the forced boundary profiles can be completed. The useful transfer here is to keep the difference inventory when zooming further in.

## Finite packing lemma

Let \(E_1,\ldots,E_j\) be pairwise disjoint subsets of one Sidon set of integers. Write \(m_i=|E_i|\), and enclose each nonempty \(E_i\) in an integer interval of length \(n_i\) (number of integer sites). For every positive integer \(h\),
\[
 \sum_i \frac{m_i^2}{n_i+h-1}\le 1+\frac{\sum_i m_i-1}{h}.
\]
For each \(i\), set \(r_i=1_{E_i}*1_{[0,h-1]}\). Its mass is \(hm_i\) and its support fits in \(n_i+h-1\) sites. Thus Cauchy–Schwarz gives \(h^2m_i^2/(n_i+h-1)\le \sum_x r_i(x)^2\). The latter equals \(hm_i+2\sum_{d>0}(h-d)_+r_{\Delta E_i}(d)\), where \(r_{\Delta E_i}(d)\) counts pairs of difference \(d\). All positive differences across all internal pairs are distinct, so summing over \(i\) leaves at most \(2\sum_{d=1}^{h-1}(h-d)=h(h-1)\) beyond the diagonal. Divide by \(h^2\). This also applies when the ambient Sidon set is very sparse.

## Consequences at the \(\sqrt N\) scale

For disjoint pieces of sizes \(m_i/N^{1/4}\to\alpha_i\) in intervals with \(n_i/\sqrt N\to\lambda_i>0\), take \(h=\lfloor N^{3/8}\rfloor\). This gives \(\sum_i\alpha_i^2/\lambda_i\le1\). A piece with \(\lambda_i=0\) has \(\alpha_i=0\), by applying the bound to any fixed positive limiting width and then sending that width to zero.

Suppose the two forced endpoint atoms in [the renewal inverse](BOUNDARY-RENEWAL-INVERSE.md) are carried by intervals with respective lengths \(n_L,n_R\), and both contain \((1/\sqrt2+o(1))N^{1/4}\) points. If \(n_L/\sqrt N\to\lambda_L\) and \(n_R/\sqrt N\to\lambda_R\) are finite, then
\[
 \tfrac1{2\lambda_L}+\tfrac1{2\lambda_R}\le1,\qquad
 \lambda_L+\lambda_R\ge2 .
\]
In particular they cannot both fit in widths \((1-\eta)\sqrt N\) for fixed \(\eta>0\). Equal limiting widths and equality force \(\lambda_L=\lambda_R=1\). The renewal inverse alone only guarantees carriers of width \(o(N^{3/4})\); this new bound does not force width \(O(\sqrt N)\).

More generally, simultaneously translate or reflect the different pieces into their individual coordinate systems, scale by \(\sqrt N\), and give each point mass \(N^{-1/4}\). For any fixed number of such pieces of uniformly bounded mass, every tuple of vague limiting measures \(\nu_i\) satisfies
\[
 \nu_i=f_i\,dx,\qquad \sum_i\int f_i(x)^2\,dx\le1 .
\]
Indeed partition the bounded testing regions into finitely many disjoint intervals with endpoints carrying no limiting mass, and apply the packing inequality to all resulting subpieces (including distinct original clusters). This bounds \(\sum_{i,I}\nu_i(I)^2/|I|\) by one. For any collection of compactly supported step functions on such intervals, Cauchy–Schwarz now bounds the integration functional by the direct-sum \(L^2\) norm. Such step functions approximate continuous compactly supported functions uniformly and are dense in the direct-sum \(L^2\). Riesz representation identifies the vague limits with the claimed densities. If both carriers have limiting width one and the forced endpoint masses above, Cauchy–Schwarz on their support makes the energy bound an equality and forces the two densities to be uniform. This conclusion is conditional on minimum carrier width, not asserted for all near-extremal sequences.

## What remains

The large-scale renewal atom can still spread over widths between \(\sqrt N\) and \(N^{3/4}\). To improve the coefficient, force a positive normalized smoothing defect for all such spreads, or give an actual near-extremal completion which makes all three defects vanish. An extraction theorem for a single unrestricted pool doesn't force this compatibility. Use the finite packing inequality to reject overcompressed fixtures before searching for completions.

Run `node research/sidon-three-defect/microscopic-packing.mjs` for exhaustive small integer tests of the finite inequality and exact second-moment identity. The statements here have written proofs; neither the new limiting statement nor an improved extremal coefficient is claimed Lean-certified. No priority claim.
