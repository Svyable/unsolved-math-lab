# Dirichlet GRH transfer: the mixed rough band in Erdős #460

**Status:** reduction from the Dirichlet-GRH prime-character estimate, with the analytic proof below. No Lean certification of this transfer, no priority claim, no claim to solve the pointwise conjecture or the remaining variance problem. The attached note’s reflection identity is not an input.

## Exact result

Take integer \(N\), fixed \(0<\delta<\beta<1\), and offsets \(N^\delta<d\le N^\beta\). Put \(D=\lfloor N^\delta\rfloor+1\), and let \(t_d=d\) or \(d/(2\log d)\), the two envelope cutoffs in [Li’s #460 paper](https://arxiv.org/html/2606.17955v2). Define \(T(n)=\sum_d d^{-1}{\bf1}_{P^-(n-d)>t_d}\) for \(N<n\le2N\). Let \(M_N\) be its exact unconditioned mean and \(M_{N,q}(a)\) its exact mean conditioned on \(n\equiv a\bmod q\).

Write \(y_*=\min_d t_d\). For \(q\le N/2\) whose prime factors are all at most \(y_*\), Dirichlet GRH implies
\[
 \|M_{N,q}(a)-M_N\|_{\ell^2(a\bmod q)}
 \ll \sqrt{q/y_*}\,\log^3(2N)+q/D+q\log(2N)/N .
\]
The norm uses normalized counting measure on **all** classes, not just reduced ones. The corresponding maximum over classes has the same bound with \(q/\sqrt{y_*}\) instead of \(\sqrt{q/y_*}\).

In particular, for fixed \(0<\eta<\delta\), all \(q\le N^{\delta-\eta}\) satisfy the prime-divisor condition for large \(N\); the normalized \(\ell^2\) error is \(O_{\delta,\beta,\eta}(N^{-\eta/2}\log^{7/2}N)\) in either envelope. For each fixed \(\epsilon>0\), Chebyshev bounds the fraction of classes with error greater than \(\epsilon\) by \(O_{\delta,\beta,\eta}(\epsilon^{-2}N^{-\eta}\log^7 N)\). On the smaller range \(q\le N^{\delta/2-\eta}\) the convergence holds in **every** class. These comparisons are to the exact finite mean, not to its Buchstab approximation.

## Proof

**1. One character at a time.** For nonprincipal \(\chi\bmod q\), Dirichlet GRH gives \(\sum_{p\le u}\chi(p)\ll \sqrt u\log^2(2qu)\). Use the classical explicit-formula bound for \(\psi(u,\chi)\) (e.g. [Montgomery–Vaughan, Chapter 13](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf)), remove prime powers and partially sum. Imprimitive characters are covered; no assertion of uniformity in a moving modulus is inferred from a fixed-modulus PNT.

Let \(\Phi(x,y)=\#\{m\le x:P^-(m)>y\}\), including \(1\). Every counted \(m>1\) has the unique decomposition \(m=sp\) with \(p=P^+(m)\). The residual \(s\) is \(y\)-rough, \(s\le x/y\), and the prime window is \(p>y,\ p\ge P^+(s),\ p\le x/s\); for \(s=1\) omit the \(P^+\) constraint. The weak endpoint is essential: powers \(p^k\) are not omitted or overcounted. Every residual contributes
\(\chi(s)\sum_p\chi(p)\) on that window, bounded by \(O(\sqrt{x/s}\log^2(2qx))\) even with an included endpoint. Summing over **all** \(s\le x/y\) as an upper bound gives
\[
 |S_\chi(x,y)|:=\left|\sum_{m\le x,\ P^-(m)>y}\chi(m)\right|
 \ll 1+\frac{x}{\sqrt y}\log^2(2qx).
\]
We only use \(2\le y\le x\), so the \(1\) is absorbed.

**2. Orthogonality before summation.** Put \(C_c=\#\{m\le x:P^-(m)>y,\ m\equiv c\bmod q\}\) and \(w_q(c)=(q/\varphi(q)){\bf1}_{(c,q)=1}\). If the prime factors of \(q\) are at most \(y\), all counted integers are units. Nonunits give \(C_c=w_q(c)=0\). On units, the principal Fourier term is exactly \(\Phi(x,y)\), not an approximation. Orthogonality yields
\[
 \frac1q\sum_{c\bmod q}|q C_c-w_q(c)\Phi(x,y)|^2
 =\frac{q}{\varphi(q)}\sum_{\chi\ne\chi_0}|S_\chi(x,y)|^2
 \ll \frac{q x^2}{y}\log^4(2qx).
\]
Taking the triangle inequality pointwise instead gives \(O(qx\log^2(2qx)/\sqrt y)\). This is the source of the square-root saving; there is no use of prime-pair independence.

**3. Move the offset, keep the exact mean.** First use \(q/N\), not the exact class denominator, to normalize each shifted window. Apply step 2 at \(x=2N-d\) and \(x=N-d\), \(y=t_d\), with \(c=a-d\). Shifting \(a\) permutes the classes. Minkowski with weights \(1/d\) gives the displayed square-root term, since \(x\asymp N\) and \(\sum_d 1/d=O(\log(2N))\). For the modeled main term we must remove the multiplier \(w_q(a-d)\) after summing. Its centered partial sums have absolute value \(\le q\): complete periods vanish, and the sum of its nonnegative weights in one period is \(q\). Crucially, each of
\[
 d\longmapsto \frac{\Phi(2N-d,t_d)}{Nd},
 \qquad d\longmapsto \frac{\Phi(N-d,t_d)}{Nd}
\]
is nonnegative and nonincreasing and starts at \(O(1/D)\). Partial summation separately on each term gives \(O(q/D)\), uniformly in \(a\); no quantitative Buchstab approximation is needed. Finally the class has \(N/q+O(1)\) members, and \(T(n)\le O(\log(2N))\), so replacing \(q/N\) by the exact inverse count costs \(O(q\log(2N)/N)\). This proves both bounds.

## What to use it for

- **#460:** Growing residue projections of the positive-power mixed band are now controlled. For every \(q\)-periodic test \(f\) with mean zero under the actual dyadic distribution, Cauchy–Schwarz bounds its covariance with \(T\) by the displayed error times \(\|f\|_2\), up to an absolute norm-equivalence factor. One can use primorials within range. This does **not** control the fluctuations *inside* residue classes: the mixed two-point covariance, the subpower-to-power transition, and the original pointwise inequality remain separate.
- **#1103:** Dirichlet \(L\)-functions estimate prime character sums. The legal-extension indicator excludes **additive** classes modulo prime squares and candidates are not required to be prime. No deduction of its uniform maximal gap from GRH, and no replacement for either of the two losses in [the sieve audit](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md).
- **#514 and #1115** are complex-analytic in a different sense; this gives no Hall, ascent, inverse-ray or gauge estimate. **#1168 and #1218** concern combinatorial set theory; no role identified. Do not add a GRH dependency to those branches.

## Source audit and next checkpoint

The supplied paper’s mirror-pair identity is exact but holds even off the line. For \(a=1/2\), \(z=3/4+i\), \(x=4\), the reflected pair’s normalized squared magnitudes are \(2,1/2\): their product is \(1\), and the self-norm of the two-term history also has normalized value \(1\), although neither constituent lies on the line. Theorem 1 is a valid equivalence because the quantified histories include singletons. The arithmetic input is the independently named half-plane nonvanishing statement in [the community Lean repository](https://github.com/leanprover-community/riemann-hypothesis/blob/main/src/Statements.lean), not that equivalence. The theorem concerns Dirichlet \(L\)-functions, not all automorphic or motivic \(L\)-functions. We have inspected the public statement and [Alpöge's announcement](https://alpo.ge/remark.pdf), not replayed the upstream proof or the explicit-formula bridge ourselves. Keep the dependency explicit.

Next: try a shifted short-window theorem for the largest-prime residual sums or isolate the exact pair-correlation estimate on \(N^\delta<d\le\sqrt{2N}\). Do not treat small residue projections as a variance bound. The reusable finite formalization target is the Parseval identity extended by zero from units to all residues, followed by the monotone-weight partial-summation lemma.
