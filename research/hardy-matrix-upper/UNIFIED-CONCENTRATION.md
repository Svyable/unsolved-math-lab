# One tail, two moments, one concentration checker

The large-dimension part of the [Hardy upper proof](ALL-DIMENSIONS.md) no longer needs a separate extreme-spike proof. **One checker covers every dimension \(n\ge21\) and every top share \(m\ge1/4\), all the way to \(m=1\).** The existing stable-rank-four result covers \(m\le1/4\) there. The existing small-dimension arguments are only needed for \(3\le n\le20\). This simplifies the prior proof of [Kovalev's upper inequality](https://arxiv.org/html/2607.17373v1#S6); it is not a new resolution of the lower inequality.

Normalize the squared singular values to have mass one. Pin the largest share \(m\), and let \(S=1-m,\ L^2=\sum_i b_i^2,\ q=L/S\) for the remaining tail. When \(S=0\), take \(q=1\), a convention that leaves both bounds unchanged. The two sides use the same tail statistics in different ways:

1. **The half-moment:** the [Lean Gaussian–gamma bridge](PINNED-MOMENT-LEAN.md) replaces the tail by a gamma with the same mass and square sum. On each box use \(q_+\) to get a lower bound, then just the two \(m\) endpoints by concavity. At \(m=1\) the gamma contribution vanishes, and the pointwise comparison extends by continuity.
2. **The dual:** use the [Lean finite probe bound](DIRECT-DUAL-LEAN.md) with \(z_0=x,\ z_i=yb_i/L\). The sum of squares of the probes is \(x^2+y^2\), regardless of dimension. If each tail weight is at most \(C\), the reciprocal part obeys
   \[
    \sum_i\frac{b_i}{1+2yb_i/L}\le S-\frac{2yL}{1+2y C/L}.
   \]
   Indeed the individual loss from \(b_i\) is \(2yb_i^2/[L(1+2yb_i/L)]\). Bound the denominator above using \(C\) and sum. When \(L=0\) all tail weights vanish; use zero tail probes and the same limiting bound. The fourth-power dual is bounded by \((1+2x^2+2y^2)[m/(1+2x)+S-2yL/(1+2yC/L)]^2\).

## Make Cauchy–Schwarz work in both directions

Small \(q\) forces *large dimension*. Since \(S^2\le (n-1)L^2\), in a box with \(q\le q_+\) the actual \(n\) is at least \(1+\lceil q_+^{-2}\rceil\). Round the lower bound down to an odd integer (and cap it at 65 for the exact integer recurrence). The factor \(F_n\) decreases, so this gives an upper bound for the spherical normalization. This removes the earlier hand-chosen \(n=33\) versus \(n=37\) split.

In a bounded dimension band, Cauchy–Schwarz also gives *smaller tail spikes*. If the tail has at most \(k\) coordinates, for any coordinate \(b\) one has \((S-b)^2\le (k-1)(L^2-b^2)\). Rearrangement gives
\[
 C/L\ \le\ \min\!\left(1,\frac{1+\sqrt{(k-1)(k q^2-1)}}{kq}\right)
\]
when \(C=\max b_i\). The checker uses \(q_+\) for the numerator and \(q_-\) for the denominator, rounds the square root upward, and never uses this quotient when \(q_-=0\). It discards only boxes ruled out by \(kq^2\ge1\) or \(q^2(1-m)\le m\). At fixed upper cap ratio and fixed probes, the reciprocal enclosure decreases in \(q\) and is affine in \(m\); use \(q_-\) and the larger of the two endpoint values before squaring. The actual reciprocal sum is nonnegative and bounded by this maximum, so squaring the bound is safe on every box containing a feasible point.

## Replay

Run `node research/hardy-matrix-upper/unified-concentration.mjs` from the repository root. It retained the earlier strict factor \(5001/5000\), using directed BigInt arithmetic:

| Dimensions | Accepted | Infeasible | Unresolved |
|---|---:|---:|---:|
| \(n\ge27\), no finite support cap | 433 | 4 | 0 |
| \(21\le n\le26\), \(k=25\) | 892 | 19 | 0 |

The older proof used a separate high-spike check with 203,000 coarse boxes and 24,700 refined boxes in addition to the middle-strip and finite-dimension checks. Those files remain as independent cross-checks, not dependencies of the new \(n\ge21\) argument. The cap-aware reciprocal comparison, maximum-weight estimate, and full fourth-power dual certificate are checked in [HardyDirectDual.lean](lean/HardyDirectDual.lean); the BigInt acceptance and spherical normalization remain outside Lean. No referee or priority claim.
