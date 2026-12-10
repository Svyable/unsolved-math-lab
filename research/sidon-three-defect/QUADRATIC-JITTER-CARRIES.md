# Quadratic jitter has the right pair law but loses a sixth of its first two columns to carries

Let \(p\) run through odd primes, and let \(f(i)\) be the least residue of \(A i^2+B i+C\bmod p\), \(A\ne0\bmod p\). Put \(a_i=pi+f(i)\), \(0\le i<p\). Unlike the classical Erdős–Turán spacing \(2pi\), this places one mark in each cell of width \(p\), the width needed to match mean-spacing density. Uniformly in the polynomial:

* At scale \(p\) the normalized positive pair measure converges to \(\min(s,1)\,ds\), matching the independent jitter model. Its three-offset law need not match: the second finite difference is exactly \(2A\bmod p\).
* Exactly \((1/6+o(1))p\) distances occur both as a one-cell pair and as a two-cell pair.
* Any Sidon subset of these marks deletes at least \((1/24-o(1))p\) marks. This is a construction-specific obstruction, not a bound for arbitrary Sidon sets or a comparison to the full saturation profile.

## Pair law and owners

For each fixed \(k\ne0\), the two offsets \(f(i)/p,f(i+k)/p\) equidistribute on the unit torus. For a fixed nonzero frequency pair, the exponential sum is quadratic unless the frequencies sum to zero; in that case its linear coefficient is nonzero for sufficiently large \(p\). The nonconstant quadratic sums have magnitude \(\sqrt p\), by expanding the square and using character orthogonality; linear sums vanish. This is uniform in \(A,B,C\). The resulting positive-distance law is the sum of triangular densities centered at the positive integers \(k\), hence \(\min(s,1)\). Only finitely many \(k\) matter on a compact interval, and endpoint truncation loses only \(O(k)\) pairs. In contrast the offset triples obey a fixed torus linear constraint (for \(A=1\) its right side tends to zero), whereas independent uniforms give that constraint measure zero.

For a nonzero offset residue \(d\) there is a unique cyclic owner in each column \(k=1,2\): the modular equation \(f(i+k)-f(i)=d\bmod p\) is an invertible affine equation in \(i\). If \(u=f(i_1)\), \(v=f(i_2)\), the offsets collide as actual differences precisely when \(u+d<p\le v+d\). The one-cell owner then has true offset \(d\) and the two-cell owner true offset \(d-p\). Removing cyclic wrap deletes at most three owner cases.

## Exact carry mass

Complete the square \(f(j)=A(j+s_0)^2+\beta\bmod p\), and set \(x=(A(j+s_0)\bmod p)/p\), \(v=f(j)/p\), where \(j=i_2\). The pair \((x,v)\) is uniformly equidistributed by the same character argument. The exact modular formulas say
\[
 d/p=\{4x+\eta\},\qquad f(i_1)/p=\{4v+6x+\alpha\}
\]
for phases \(\eta,\alpha\) depending on the coefficients. For the second identity, the first owner satisfies \(i_1+s_0=2(j+s_0)+3/2\bmod p\); expand the square. Write \(a=\{4x+\eta\}\); averaging over its four inverse branches averages over phases differing by \(1/2\), with a constant shift absorbing \(\eta\). The carry mass is therefore the average of the integrals over \(0\le a\le1,\ 1-a\le v\le1\) of
\[
 {\bf 1}_{[0,1-a)}(\{4v+\tfrac32 a+\alpha'+b/2\}),\qquad b=0,1.
\]
The zero Fourier mode gives \(\int_0^1 a(1-a)\,da=1/6\). Odd modes cancel in the average. For each nonzero even mode \(m\), the integral in \(v\) gives a factor \(1-e^{-2\pi i4ma}\) and the indicator contributes a factor \(1-e^{2\pi ima}\), up to factors independent of \(a\). After multiplying by \(e^{2\pi i(3/2)ma}\), the four frequencies are \(m\) times \(3/2,5/2,-5/2,-3/2\). All are nonzero integers, so the integral in \(a\) vanishes. Fejér averaging justifies termwise evaluation and bounded passage to the indicator. The polygon boundaries are null; uniformity in the phases follows by compactness and uniform equidistribution (along a convergent subsequence, only a shrinking neighborhood of finitely many boundary lines changes). This proves the claimed count.

Each removed mark invalidates at most four owner pairs (two in each of columns 1 and 2); each pair is part of at most one collision between those columns. Thus one must delete at least a quarter of the collisions. This is a linear loss in \(p\), even though every fixed-scale pair statistic has the correct limit before imposing uniqueness.

## Checks and provenance

Core Lean checks the neighboring-column and one-cell carry arithmetic; the equidistribution and deletion bound are written proofs. The replay checks 182,396 modular owner rows and 25 exact torus area controls. For \(p=100003,A=1,B=C=0\) it counts 16,628 actual collisions after excluding wrap. The wider-spacing quadratic construction is classical; see [Drakakis, Golomb ruler constructions](https://www.aimsciences.org/article/doi/10.3934/amc.2009.3.235). No novelty claim.

The point is an arithmetic control for the triple program: a deterministic offset process can match the pair law while its joint offsets and integer owners make it unusable as a dense completion. Next seek a condition forcing this kind of carry conflict for *general* near-saturation, not merely polynomial jitters.
