# A one-sided local reduction for pointwise Erdős #460

**Scope:** [Erdős #460](https://www.erdosproblems.com/460) asks whether the *truncated greedy sum* diverges as \(n\to\infty\); the untruncated series is a different statement. The upper bound for the supremal pairwise-coprime sum in [Li §6](https://arxiv.org/html/2606.17955v2#S6) concerns #1210, not #460. The translation argument below is unconditional. The quantitative exceptional-set estimate is derived from ordinary RH and [the fixed-power window proof](FULL-HAAR-LAW-RH.md), still a written proof draft. Neither settles the pointwise conjecture.

## 1. A bad input forces a whole interval of bad tails

Write
\[
 L(n)=\sum_{0<d<n}\frac{{\bf1}_{P^-(n-d)>d}}{d}.
\]
It is a pointwise lower bound for either truncated greedy sum \(W_b(n)\); whenever a prime divides \(n-d\) and an earlier translate, it divides their positive difference, at most \(d\). Thus every self-rough offset is forced, also with initial offset zero. For every integer \(h\ge0\),
\[
  \sum_{h<d<n+h}\frac{{\bf1}_{P^-(n+h-d)>d}}{d}\le L(n).
  \tag{T}
\]
Indeed, map \(d\) to \(e=d-h\). The integer being tested is unchanged, \(n+h-d=n-e\); the cutoff only weakens, \(e\le d\), and \(1/e\ge1/d\). The map is injective. This is one-sided: it does not propagate the greedy selections themselves. It works for any nondecreasing roughness cutoff with unchanged lower offset start (or when the translated offsets are above that start).

Fix \(0<\delta<\beta<1\), \(D=\lfloor N^\delta\rfloor\), and
\[
 T_{N,\delta,\beta}(m)
 =\sum_{D<d\le \lfloor N^\beta\rfloor}
     \frac{{\bf1}_{P^-(m-d)>d}}d.
\]
For \(N<n\le2N\) and \(0\le h\le D\), (T) gives \(T_{N,\delta,\beta}(n+h)\le L(n)\). Hence **one successful witness to the right suffices**: to prove divergence of \(L\), and therefore both greedy variants, it is enough that for a sequence of fixed \(\delta\downarrow0\) and a fixed \(\beta\in(0,1)\), every such right interval \([n,n+D]\) contains an \(m\) with \(T_{N,\delta,\beta}(m)\ge g(\delta)\), where \(g(\delta)\to\infty\). The limit in \(N\) comes first for each fixed \(\delta\). Equivalently for this sufficient criterion, rule out runs of \(D+1\) consecutive failures at each of these thresholds. A uniform lower estimate for *every* window or for *every* individual rough count is unnecessary.

A natural threshold is \(\mu_{\delta,\beta}/2\), where
\[
 \mu_{\delta,\beta}=\int_\delta^\beta\omega(1/u)\,\frac{du}{u}
                   =e^{-\gamma}\log(1/\delta)+O_\beta(1).
\]
This is the limiting dyadic mean of the band by the usual Buchstab asymptotic, as in [the earlier mean calculation](https://github.com/Svyable/erdos-460/blob/28136f7d68c8e0624b241f1d6a0c61048649d23f/research/FullRoughResidueMeans.md). It follows by applying the uniform fixed-power asymptotic at \(N-d\) and \(2N-d\), then taking a weighted Riemann sum; the cutoffs are in a compact positive-power range. The same limit holds on every interval \([aN,bN]\) with fixed \(0<a<b\), by using its own two endpoints. The error \(O_\beta(1)\) in the last display uses the usual rapid convergence of Buchstab's function to \(e^{-\gamma}\).

## 2. An RH consequence: polynomially many bad tails and a cluster bound

Fix \(\varepsilon>0\) and \(0<\rho<1\). The smooth product-window proof, retaining its polynomial error before unsmoothing, gives
\[
 \#\{m\in[N,3N]:T_{N,\delta,\beta}(m)<\rho\mu_{\delta,\beta}\}
 \ll_{\delta,\beta,\rho,\varepsilon} N^{1-\delta+\varepsilon}
 \qquad\text{(ordinary RH).} \tag{E}
\]
Here are the quantitative details; using the final \(o(1)\) norm in the earlier writeup alone would not prove (E).

* Choose a small fixed \(\kappa>0\) with \(10\kappa<\min(\delta,\varepsilon)\), windows of integer length \(h=\lfloor N^{\delta-\kappa}\rfloor\), and cutoffs \(y\in[N^{\delta-\kappa},N^\beta]\). The prime-box product is still \(\asymp N\). In [the Plancherel estimate](FULL-HAAR-LAW-RH.md) choose the low-frequency split at \(N^\kappa\) instead of \(N^{a/8}\), use \(a=\delta-\kappa\), and shift the Mellin contour by \(0<\epsilon_0<\kappa/10\) to the right of \(1/2\). Below the split, the telescoped square-integral is \(N^{-\delta+2\kappa+2\epsilon_0+o(1)}\). Above it, the bound for the products yields \(N^{-\delta+\kappa+2\epsilon_0+o(1)}\) after multiplying by the inverse log-window length. The model factors' smooth Fourier decay at \(N^\kappa\) can be made arbitrarily strong, with constants depending on \(\kappa\). Frequencies beyond \(N^2\) are negligible by decay of the smooth log-window. The repeated-prime window error has squared \(L^2\) norm \(O(y^{-1})\). These are all \(O(N^{-\delta+4\kappa})\).
* Keep the smooth physical-window bracket width parameter \(\eta>0\) **fixed**. For each fixed cutoff and window length the absolute scaled-count error is bounded pointwise by the sum of a nonnegative residual with the polynomial \(L^2\) estimate and a deterministic \(O_{a,\beta}(\eta/\log N+\log^{-2}N+(h/N)/\log N)\). To see this, partition \([N/2,4N]\) into \(O_\eta(1)\) bounded-ratio pieces as in the earlier argument, use the two smooth log-window bracket errors and the repeated-prime error as the nonnegative residual, and use the integrals of the bracketing kernels for the deterministic term. Restricting the translated integer intervals to the common range preserves the residual estimate, since the count and its deterministic error bounds can be taken on each whole unit cell when \(h\) is integral. More explicitly, a step count whose error satisfies \(|f(x)|\le b+E(x)\) for real \(x\), with \(b\) constant, has the same bound at integer \(j\) with \(E\) replaced by its average on \([j,j+1)\); Jensen preserves the normalized squared bound.
* Freeze the cutoff and weights over blocks as in the full-band proof, using positive upper and lower envelopes and endpoint errors. Minkowski costs at most \(O(\log N)\) in summing \(h/d\), already absorbable in \(\varepsilon\). The cutoff-model difference is \(O(\log^{-2}N)\), and weight flattening costs \(O(h/D)=o(1)\) times the bounded deterministic main term, with the random portion absorbed in the residual. The final short block is \(O(h/D)\) even without sifting. Consequently \(|T_{N,\delta,\beta}(m)-C_N|\le C_{\delta,\beta}\eta+o(1)+E_N(m)\) with \(\mathbb E E_N(m)^2=O(N^{-\delta+\varepsilon})\), on \([N,3N]\). Here \(C_N\) is the sum of the frozen model main terms. Averaging and using the Buchstab mean gives \(|C_N-\mu_{\delta,\beta}|\le C_{\delta,\beta}\eta+o(1)\). Choose \(\eta\) small compared with \((1-\rho)\mu_{\delta,\beta}\), now fixed and positive. Every bad tail forces \(E_N\) above a positive constant. This proves (E) by Markov on \(E_N^2\). No independence of bad tails is used.

For any fixed \(M\) choose \(\delta,\beta,\rho\) with \(\rho\mu_{\delta,\beta}>M\). Then every \(n\in(N,2N]\) with \(L(n)\le M\), or with either \(W_b(n)\le M\), generates the whole future block \([n,n+D]\) in the exceptional set of (E). As \(2N+D\le3N\), any family of low inputs separated by more than \(D\) has cardinality
\[
 O_{\delta,\beta,\rho,\varepsilon}(N^{1-2\delta+\varepsilon}).
\]
Taking a maximal separated family covers all low inputs by that many intervals of length at most \(2D+1\). In particular there is a polynomial-saving global bound for bounded values. The cluster count is **not** a proof that there are none. For large \(M\) the needed \(\delta\) is small, and the power \(1-2\delta\) is positive.

## 3. Precise remaining target

The RH fluctuation proof solves a global average problem, not this maximum-run problem. At a fixed small exponent \(\delta\), to prove the right-witness criterion via global exceptional counts alone would take \(o(N^\delta)\) exceptional values, not the \(O(N^{1-\delta+\varepsilon})\) above. A weaker and better-focused target is a local statement: a lower bound for the maximum (or just the mean) of the band sum on *each right interval of length \(N^\delta\)*. In the frequency proof the square-root Mellin bound gives a pointwise short-window error of order \(N^{1/2}/h\) times subpowers for normalized counts; this only handles \(h>N^{1/2+\epsilon}\). That edge cannot approach the small \(\delta\) needed for an arbitrarily large lower bound. The next step should address clustering/local energy, rather than re-prove another global limit law.

**Replay:** `node research/erdos-460-grh/translation-replay.mjs` checks the finite injection, monotone rough cutoff and reciprocal inequality with exact integer weights. It does not replay the RH estimate.
