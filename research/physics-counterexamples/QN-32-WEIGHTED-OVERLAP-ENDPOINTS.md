# QN-32: Weighted diamond limits at both overlap endpoints

## Statement

In the ideal two-probe survival-loss model of [Lin–Li](https://arxiv.org/html/2611.40682v1), use the tangent coefficient C(c,w) of [QN-31](QN-31-UNEQUAL-WEIGHT-DIAMOND.md), where c is the overlap modulus and w is the first probe weight. Put δ=2w−1, s=1−δ²=4w(1−w), q=1−c², and k=(1+c)². Ancillas are permitted. Uniformly for 0<w<1,

    sqrt(s) c C(c,w) = 2+O(c)                         as c→0;
    sqrt(s q) C(c,w) = 2k/c+O(q) = 8+O(q)            as c→1.

The positive lower bound in both regimes is the elementary product witness from QN-28: choose hy=δ c sqrt(q) κ and hx=hz=0. It gives C≥2k/(c sqrt(s q)). The upper bounds below show that the naive weight rescaling, although strictly too small at every fixed unequal weight and overlap, gets the leading blow-up right at both singular ends, even when w varies with c. This does not solve the exact interior curve.

## Nearly orthogonal probes

For the generator in QN-31 write D_L for ρ↦LρL*−{L*L,ρ}/2 and K_H for −i[H,ρ]. Let L=X+icY. The covariance budget directly gives s c²(q κ²+hx²)≤1. Separately, minimizing over its companion variable gives s hy²≤1 and s q hz²≤1. The diamond norm of κD_X+hx K_X is exactly 2 sqrt(κ²+hx²): in the X eigenbasis the map multiplies the off-diagonal blocks by a conjugate pair of complex scalars of that modulus. For a pure input on system and ancilla the off-diagonal block has trace norm at most 1/2, attained at equal X populations. The difference D_L−D_X is 2c tr(·)Z+c²D_Y as in QN-29, hence its diamond norm is at most 4c+2c², since ||Z||₁=2. The remaining commutator is bounded by 2 sqrt(hy²+hz²). These give the explicit bounds

    2k/sqrt(q) ≤ sqrt(s)c C
      ≤ [2+4c+2c²]/sqrt(q) + 2c sqrt(1+1/q).

This uses the ancilla form of the diamond variational principle; see [Watrous §3.3](https://cs.uwaterloo.ca/~watrous/TQI/).

## Nearly coincident probes: a quadratic error

Assume c≥9/10. Use the one-negative-eigenvalue Rayleigh bound of QN-28 for a pure system–ancilla input ψ and unit testing vector η. Set z=|〈η,ψ〉| and r=z sqrt(1−z²). The negative Rayleigh quotient has dissipative coefficient bounded above by P(z)=u z²+2cz, where u=1+c²; each coherent coefficient has absolute value at most 2r. In the QN-31 budget, (pκ,hy) and (c hx,sqrt(q) hz) are independent blocks with matrix [[1,−δ],[−δ,1]], where p=c sqrt(q). Applying its inverse to the two coefficient vectors and bounding |δ|≤1 shows

    (sqrt(s q) C/2)² ≤ sup_z [
      P(z)²/c² + 4 (P(z)/c) sqrt(q) r
      + 4 r² (q+(1+sqrt(q)/c)²)
    ].

The dissipative calculation drops a nonpositive jump square, so using P for κ≥0 is safe. The coherent estimates apply with an arbitrary ancilla.

The QN-28 factorization gives (k²−P(z)²)/c² ≥ [k(k+u)/c²] r², also at the endpoints by continuity. Here k(k+u)/c²≥18, while 4(q+(1+sqrt(q)/c)²)≤10 because q≤1/5 and sqrt(q)/c≤1/2. Also 4P/c≤18. Hence the bracket is at most k²/c²−8r²+18 sqrt(q)r ≤ k²/c²+81q/8 by completing the square. We have proved the explicit two-sided bound

    2k/c ≤ sqrt(s q) C ≤ 2 sqrt(k²/c²+81q/8)     (c≥9/10).

In particular the derivative-scale error is controlled uniformly without an assumption that a product witness always maximizes the interior problem.

## Evidence and scope

Run `node research/physics-counterexamples/overlap-endpoint-laws.mjs`. It repeats the rational high-overlap envelope on 337,050 exact cases, with 18,725 z=1 controls. The uniform statements are written proofs, not Lean certificates or priority claims, and concern ideal channels, not experimental hardware. The next gate remains the exact interior unequal-weight coefficient or a genuine ancilla versus product gap.
