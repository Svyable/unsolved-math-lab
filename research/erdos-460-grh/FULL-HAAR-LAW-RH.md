# RH removes the fixed-power noise in Erdős #460

**Status:** written RH-input proof, not yet Lean-checked or independently refereed. Only ordinary RH is used here, not Dirichlet GRH. The pointwise Erdős inequality is not addressed. This is stronger than [the residue-mean result](RESIDUE-TRANSFER.md): it bounds the actual fluctuation, not merely its projection onto residue classes.

## Results

For either rough envelope from [Li's paper](https://arxiv.org/html/2606.17955v2), put \(I_d(n)={\bf1}_{P^-(n-d)>t_d}\) with \(t_d=d\) or \(d/(2\log d)\), starting at the usual offsets. Write \(\mathbb E_N\) for uniform average over the integers \(N<n\le 2N\). For fixed \(0<\delta<\beta<1\), assuming RH,
\[
 \left\|\sum_{N^\delta<d\le N^\beta}\frac{I_d(n)-\mathbb E_N I_d}{d}
 \right\|_{L^2(\mathbb E_N)}\longrightarrow 0.
\]
In particular \(\beta\) can straddle \(1/2\); this includes the mixed composite/prime range. This is an \(L^2\) small-error result, not a variance leading term for very short intervals.

Combined with the [small-offset shell estimate](https://github.com/Svyable/erdos-460/blob/28136f7d68c8e0624b241f1d6a0c61048649d23f/research/FullVarianceLogShells.md), this gives the **full centered dyadic limiting law** under RH for each envelope and jointly: the limit is exactly the centered profinite Haar sum. There is no extra fluctuation independent of, or invisible to, the profinite residue. Both full greedy sums have the same joint Haar description upon adding their respective proper parts (and subtracting their means).

## 1. One smooth prime factor, including the continuous main term

Use the Fourier convention \(e^{-itv}\) in \(v=\log x\). Let \(w\) be smooth, supported in \([1/2,2]\), with uniformly bounded derivatives of every fixed order, and \(P\ge N^a/C\) for a fixed \(a>0\), \(P\ll N\). Define
\[
 A_P(t)=\sum_p w(p/P)p^{-1-it},\qquad
 B_P(t)=\int_0^\infty \frac{w(u/P)u^{-1-it}}{\log u}\,du .
\]
For \(|t|\le N^2\), RH gives, for each fixed \(0<\epsilon<1/4\),
\[
 A_P(t)-B_P(t)\ll_\epsilon P^{-1/2+\epsilon}\log^C(2N).
\]
Also \(B_P(t)\ll_A (\log P)^{-1}(1+|t|)^{-A}\) for every fixed \(A\).

For the first assertion insert \(\Lambda(m)/\log m\) in the sum over integers. The error from prime powers \(p^j\), \(j\ge2\), is \(O(P^{-1/2}\log(2P))\) by counting powers in the support. Apply Mellin inversion to \(W_P(s)=\int w(v)(\log(Pv))^{-1}v^{s-1}\,dv\) on \(\Re s=1\), obtaining the integral of \(P^sW_P(s)(-\zeta'/\zeta)(1+it+s)\). Shift to \(-1/2+\epsilon\). Only the pole \(s=-it\) is crossed and its residue is \(B_P(t)\). On the new line, the standard local partial fraction formula for \(\zeta'/\zeta\) gives \(O_\epsilon(\log^2(2+|t+\Im s|))\): the nearby zero terms have denominators separated by \(\epsilon\) under RH, their number in a bounded interval is \(O(\log(2+|t+\Im s|))\), and the remaining error is logarithmic. The pole at 1 is bounded away on that line. Rapid decay of \(W_P\) proves the integral estimate and justifies dropping horizontal sides. The second assertion is integration by parts in \(\log u\). See [Montgomery–Vaughan, Chapter 13](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf) for the RH explicit-formula setting. The argument needs smooth factors: applying a sharp-cutoff PNT and partial summation can incorrectly lose a factor of \(|t|\).

## 2. Smooth, power-rough short windows

Fix \(0<a<b<1\), \(0<\theta<1\), and \(a,b,\theta\) independent of \(N\). Uniformly for \(N^a\le y\le N^b\) and integer \(N^\theta\le h=o(N)\), there is a deterministic constant \(c_{N,y}=O_{a,b}(1/\log N)\) with
\[
 \frac1N\int_{N/2}^{2N}
 \left|\frac{\#\{x<m\le x+h:P^-(m)>y\}}h-c_{N,y}\right|^2dx
 =o_{a,b,\theta}(\log^{-2}N).
 \tag{SW}
\]
The same holds for integers \(x\), since the count is constant on each integer unit interval for integer \(h\). If \(y_1,y_2\) are in the stated range and \(1/2\le y_1/y_2\le2\), then \(|c_{N,y_1}-c_{N,y_2}|\ll_{a,b}\log^{-2}N\).

**Replace the prime cutoff by a smooth bracket.** Use smooth functions \(\chi_y^-\le {\bf1}_{u>y}\le \chi_y^+\), transitioning on \([y,2y]\) and \([y/2,y]\) respectively, with both between zero and one, and multiply each by a smooth upper cutoff equal to one through \(4N\) and zero past \(8N\). For \(m\asymp N\), expand ordered prime products and divide by \(k!\) in the \(k\)-factor term. We only need \(1\le k\le K\), where \(K=\lceil 2/a\rceil+1\) suffices as every prime factor has size \(\ge N^a/2\). For squarefree \(m\) each expansion coefficient is exactly the product of cutoff weights. For repeated primes it is that product divided by the factorials of the multiplicities, hence between zero and one. The upper bracket can therefore lose only integers divisible by \(p^2\) for some \(p\ge y/2\). There are \(O(N/y)\) such integers in \([N/4,4N]\), by summing \(N/p^2\). Their count in a window divided by its length \(h\) is \(O(1)\) pointwise and \(O(1/y)\) on average; its \(L^2\) norm is \(O(y^{-1/2})\). This also applies to log-windows of length comparable to \(h/N\) with bounded smooth window weights. The term \(m=1\) is outside the range.

**Keep only prime-scale boxes that meet the desired product range.** Use a smooth dyadic partition of unity of the prime factors, writing each as \(\sum_P w_P(u/P)\), with supports \([P/2,2P]\) and derivative bounds uniform in the box, incorporating the preceding cutoffs. For each fixed \(k\) retain all boxes whose product supports intersect \([N/4,4N]\); then \(\prod_iP_i\asymp_k N\). There are \(O_a((\log N)^K)\) boxes. Define the discrete log measure in each box as the convolution of \(\sum_p (w_P(p/P)/p)\,\delta_{\log p}\), and the continuous model as the convolution of the factors \(w_P(e^v/P)/v\,dv\). Sum each with coefficient \(1/k!\). Locally on the desired product range no terms are lost in either measure. This restriction matters: using the same lower bound \(P_i\ge y/2\) on every factor would not recover square-root cancellation in \(N\).

**Plancherel after multiplication.** Let \(\Delta\nu\) be the signed difference of these discrete and continuous measures, on the whole log line after box selection. For \(|t|\le N^\xi\) with \(\xi=a/8\), telescope each product of \(A_{P_i}\) against the corresponding product of \(B_{P_i}\). The other factors are bounded by powers of \(\log N\) using their masses. Thus
\[
 |\widehat{\Delta\nu}(t)|\ll N^{-a/2+\epsilon+o(1)}\qquad (|t|\le N^\xi),
\]
using \(P\ge N^a/C\) and \(P^\epsilon\ll N^\epsilon\). For \(N^\xi<|t|\le N^2\) each continuous factor has arbitrary power decay in \(N\); each discrete factor is therefore \(O(P_i^{-1/2+\epsilon}\log^C N)\). The products are \(O(N^{-1/2+\epsilon+o(1)})\). For \(|t|>N^2\) use the polylogarithmic total mass bound.

For any fixed smooth compactly supported log-window \(K\), use \(K_\lambda(v)=\lambda^{-1}K(v/\lambda)\), with \(\lambda\asymp h/N\). Plancherel splits its squared error into
\[
 O\big(N^{\xi-a+2\epsilon+o(1)}
       +\lambda^{-1}N^{-1+2\epsilon+o(1)}
       +(\log N)^{O_a(1)}\lambda^{-2A}N^{2-4A}\big)=o(\log^{-2}N).
\]
Choose \(\epsilon<\min(a,\theta)/20\) and \(A\ge3\). The final term follows by integrating \((\lambda |t|)^{-2A}\) from \(N^2\) onward. The estimate is on the whole log line, so restricting or shifting a dyadic interval causes no uniformity loss.

**Compute and unsmooth the main term.** On the required \(v\)-range the model density is \(\sum_{k=1}^K g_y^{*k}(v)/k!\), with \(g_y(v)=\chi_y(e^v)b_N(e^v)/v\), where \(b_N\) is the upper cutoff. Here \(\|g_y\|_\infty=O(1/\log N)\), \(\|g_y\|_1=O_a(1)\), \(\|g_y'\|_1=O_a(1/\log N)\). For \(k\ge2\) use the last bound on one factor and the sup bound on a second to show the density varies by \(O(1/\log^2N)\) as \(v\) varies over the fixed-length log range. For \(k=1\), the density there is \(1/v\) and has the same variation bound. The two cutoffs give main terms differing by \(O(1/\log^2N)\), by telescoping: the replaced factor has \(L^1\) difference \(O(1/\log N)\) (its variation is in a log interval of bounded length) and another factor has sup norm \(O(1/\log N)\); the single prime term is unchanged. The same argument handles \(y_1/y_2\in[1/2,2]\). Choose \(c_{N,y}\) to be the lower model density at \(\log N\).

For completeness, on a subinterval \([X,(1+\eta)X]\) of the \(x\)-range, the actual log-window width \(\log(1+h/x)\) is bracketed by its values at the two endpoints, which differ relatively by \(O(\eta)\). For each fixed width use smooth nonnegative lower and upper brackets for the indicator of \((0,1]\), with integrals \(1+O(\eta)\), and apply the preceding Plancherel estimate after rescaling. Use the prime-cutoff brackets and the repeated-factor estimate as above. On the actual window the factor changing \(1/m\) weights to an ordinary count lies between \(x\) and \(x+h\); thus \(x\log(1+h/x)/h=1+O(h/N)\), giving precisely \(c_{N,y}\) in absolute windows. The bounded distortion from \(dx/N\) to \(dv\) does not affect the norm. Sum the estimates on the \(O(1/\eta)\) subintervals, first take \(N\to\infty\) with \(\eta\) fixed, then \(\eta\downarrow0\); the relative error is \(O(\eta)+o_\eta(1)\). This proves (SW) with the claimed uniformity.

## 3. Transfer to the weighted band

Tile \((N^\delta,N^\beta]\) with blocks of \(h=\lfloor N^{\delta/2}\rfloor\) offsets. The last incomplete block costs \(O(h/N^\delta)\) even without sieving. On each block, monotonicity brackets the varying \(t_d\) between its endpoint cutoffs, whose ratio is at most two. Their nominal densities differ by \(O(\log^{-2} N)\). Apply (SW) at these endpoints with \(a=\delta/2\), any \(b\in(\beta,1)\) and \(\theta<\delta/2\). All shifted counting windows are within the common range \([N/2,2N]\) for \(N\) large. Normalize the squared errors by \(N\), so that restricting each error to its specific translated interval costs no factor. Each block count is its deterministic model \(h c_{N,y}\) plus \(o(h/\log N)\) in \(L^2\), uniformly. Use weight \(1/d\) at the first offset in the block; the relative variation is \(O(h/N^\delta)\). The weighted block counts with frozen weights have bounded \(L^2\) norm by Minkowski, since \(\sum_{\rm blocks} h/d=O(\log N)\). Variation of the weights and the sum of block errors give \(o(1)\) in \(L^2\) for the full band. Replacing the deterministic center by the band's exact expectation can only improve the centered norm.

## 4. Recover the whole Haar law

For fixed large \(R\) and sufficiently small fixed \(\delta\), clip the small-offset shells at \(R\) and \(N^\delta\) in [the shell estimate, §§1–2](https://github.com/Svyable/erdos-460/blob/28136f7d68c8e0624b241f1d6a0c61048649d23f/research/FullVarianceLogShells.md). Each clipped shell still has \(O(1)\) modeled mass and whole later-offset rows. The total diagonal-error norm is \(O(R^{-1/2})\); summing the square roots of the relative-sieve errors gives \(O(e^{-c/\delta})\); the additive errors vanish as \(N\to\infty\). This gives
\[
 \limsup_N\left\|\sum_{R<d\le N^\delta}
       \frac{I_d-\mathbb E_N I_d}{d}\right\|_2
 \ll R^{-1/2}+e^{-c/\delta}.
\]
The upper sliver \(d>N^\beta\) has pointwise mass \(O(1-\beta+1/\log N)\) by [Li's Lemma 2.3](https://arxiv.org/html/2606.17955v2), summed over doubling blocks. Use §3 for the middle, then let \(\beta\uparrow1\) and \(\delta\downarrow0\) after the \(N\)-limit. The limsup \(L^2\) distance between the full centered sum and the \(R\)-truncated centered sum is \(O(R^{-1/2})\).

The fixed truncation is periodic and tends to the corresponding Haar law; this also holds jointly with any fixed residue coordinate. On the Haar side the signed complete-residue row estimate bounds the tail variance by \(\sum_{d>R} d^{-2}\). Thus the Haar truncations are \(L^2\)-Cauchy, and the empirical full centered sums converge jointly to their Haar limits, with convergence of variances and covariance. The full uniform moment bounds in the shell note give convergence of all fixed moments by uniform integrability. Centering by \(e^{-\gamma}\log\log N\) instead adds the deterministic constant from [the full-mean calculation](https://github.com/Svyable/erdos-460/blob/28136f7d68c8e0624b241f1d6a0c61048649d23f/research/FullRoughResidueMeans.md).

For both greedy conventions, \(W_b=L+P_b\) with proper part \(P_b\). The fixed-offset truncations of each proper part are periodic in the **same** residue variable. Their [uniformly vanishing mean tails](https://github.com/Svyable/erdos-460/blob/28136f7d68c8e0624b241f1d6a0c61048649d23f/research/ProperLimitingLaw.md) also vanish on dyadic blocks; the [uniform higher moments](https://github.com/Svyable/erdos-460/blob/28136f7d68c8e0624b241f1d6a0c61048649d23f/research/ShortIntervalsAndProperTail.md) upgrade this to \(L^2\) by interpolation. Hence the centered joint limits of \(W_b\) are \(F_L(Z)+V_b(Z)-\mathbb E V_b\) for the same Haar residue \(Z\), not independent mixtures. This does not give such a law for the supremal pairwise-coprime weight \(\mathcal M\).

**Prior art and scope.** Compare [Gorodetsky's rough-number variance paper](https://link.springer.com/article/10.1007/s00209-024-03601-w) and [the recent work on convolutions of the von Mangoldt function](https://arxiv.org/abs/2611.05000). The assertion here is only a coarse RH mean-square asymptotic for power cutoffs and power windows, sufficient for the weighted band; it does not give a sharp short-interval variance or any pointwise lower bound. The exact proof boundaries to review are the uniform dyadic Mellin shift, restricted-box Plancherel, and unsmoothing with a common window range. Keep the RH dependency explicit; no independent replay of the upstream RH formalization is claimed.

**Exact discrete replay:** `node research/erdos-460-grh/box-replay.mjs` checks 7,184 integer/cutoff cases, with 263 repeated-prime cases and 104 genuinely clipped tag paths. The rational partition is a finite surrogate for the support and factorial bookkeeping; it does not test the smooth Mellin bound or any analytic limit.
