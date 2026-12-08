# Erdős #460: smooth-core amplification and the corrected collision cost

Written arithmetic reduction for the pointwise truncated problem, not a proof of divergence. The initial unamplified collision estimate for genuinely rough targets does **not** apply here.

Fix small positive \(\eta\), \(0<\kappa<(1-\eta)/2\), and \(0<a<\min(\kappa,(1-2\kappa-\eta)/2)\). On the offset shell \([X,2X)\) take \(n\ge2X\), \(Z=X^\kappa\), and \(R=X^{1-2\kappa-\eta}\). A prime \(p\) is unavailable in the shell if its unique owner \(b(p)\) satisfies \(b(p)+p\ge2X\). Because a rejected offset and its earlier owner differ by a positive multiple of \(p\), such a prime cannot be a blocker here. Let \(U\) be the unavailable primes up to \(X^a\). Put \(\Pi_U(Y)=\prod_{p\in U,\ p\le Y}(1-1/p)^{-1}\) and \(\Pi_U=\Pi_U(X^a)\).

Count targets \(n-d=r u\) where \(r\le R\) is \(U\)-smooth (including \(r=1\)) and \(P^-(u)>Z\). The strata are disjoint since \(r\) is the full \(Z\)-smooth part. Each cofactor ranges over an interval of length \(X/r+O(1)\), with lower-sieve parameter at least \(2+\eta/\kappa+o(1)\) if the level is shortened by a polylogarithmic factor. Thus each stratum contributes \(\gg X/(r\log X)\) uniformly, by the dimension-one lower linear sieve. The truncated sum of \(1/r\) is \(\gg\Pi_U\): normalize the full Euler weights to independent geometric prime exponents, giving expected log-product \(\sum_{p\in U}\log p/(p-1)\le a\log X+O(1)\), then use Markov and the choice of \(a\). Every small prime factor of a target is unavailable, so every rejected target has a blocker \(q>Z\). Hence
\[
W_X+C_X\gg\Pi_U/\log X,
\]
where \(W_X\) is selected reciprocal weight in the shell and \(C_X\) is the weight of distinct rejected targets in this enlarged family.

For each eligible large blocker \(q\) with \(b(q)+q<2X\), \(n-d\) divided by \(q\) ranges in an interval of length \(H=X/q+O(1)\), and avoids every prime up to \(Z\) outside \(U\). For \(X/q\) larger than a fixed constant, sieve only up to \(Y=\min(Z,(X/q)^{1/4})\); the ordinary upper linear sieve on that subset of primes gives its usual Euler product times \(O(X/q)\), since the dimension upper bound is inherited from all primes. The reciprocal weight charged to \(q\) is therefore
\[
\ll \frac{\Pi_U(Y)}{q\log(2+X/q)}.
\]
The bounded \(X/q\) cases follow from the trivial count with a harmless constant. A sum over eligible \(q\) upper bounds \(C_X\) even if a target has several witnesses. Thus after dividing by the lower-bound product \(\Pi_U\), the collision kernel is attenuated by \(\Pi_U(Y)/\Pi_U\), rather than being unamplified for all \(Y\). To advance, one must control those ratios together with the owner/activation constraints across scales. No uniform pointwise bound sufficient for divergence is established.

Inputs: the standard linear sieve as recalled in [Li §2](https://arxiv.org/html/2606.17955v2#S2) and the prime-owner framework in [#460 PR #33](https://github.com/Svyable/erdos-460/pull/33). The smooth-core lower estimate can also be viewed as a lower sieve over the subset of available small primes; no novelty claim is made for that sieve input.
