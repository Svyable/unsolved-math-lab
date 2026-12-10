# Uniform exclusion of a vanishing second atom in the Hardy search

## Exact result

In the compact reduction of [Kovalev §6](https://arxiv.org/html/2607.17373v1#S6), every two-atom positive-dust maximizer, normalized to (√s,1,√y), satisfies

    1/8300 < s < 1/28,       1/20000 < y < a^(−4),       1 < a < 2.

The earlier proof gave the s bounds and the upper y bound but did not separate the remaining stationary search from y=0. This note establishes the lower y bound. The proof uses the necessary stationarity equations, not a bound on arbitrary nonstationary points. It neither proves a unique maximizer of the full problem nor verifies a sharp constant.

## Backward proof

Use the moment notation of [the saddle test](TWO-ATOM-SADDLE.md): a=EU, B=E[(1+U)/(1+yU)], J=(1+a−B)/y, j=(B−1)/(1−y), K=E[(1+U)U/(1+yU)²]. Stationarity gives aP=2 and J=aB³, while integration by parts gives B=sJ+j+3yK. These necessary equations and the previous cutoff 1<a<2, s<1/28 are the inputs. No Jacobian sign or numerical root scout is used.

Suppose y≤1/20000. Since 0≤K≤J<54 and B<3, the integration identity implies

    sJ = (1−yB)/(1−y)−3yK ≥ 1−165y.

On the other hand the stationary formula for s yields

    sJ = B²[(3−a)B−(1+a)]/(1+a)² ≤ (2−a)(1+a).

Indeed the bracket is positive by s>0, and each factor is at most its value at B=1+a. For a≥13/8 the last expression is ≤63/64, whereas 1−165/20000>63/64. Thus a<13/8.

But aP=2 now gives

    s = (2/a − 1 − yB²)/(1+a)²
      ≥ (3/13 −9/20000)/(21/8)² > 1/31.

The moment a(s,y) decreases in each variable on the region s>0, y≥0. In fact, increasing either variable tilts the U distribution by a positive decreasing function of U, so the mean cannot increase (use the sign of the covariance with U). The zero-second-atom grid certificate gives a(1/31,0)<8/5. Hence

    aP < (8/5)[1+9/20000+(13/5)²/28] < 2,

contradicting stationarity.

## Reproducibility and frontier

Run `node research/hardy-matrix-upper/two-atom-second-cutoff.mjs`. It checks the three rational comparisons and bounds the zero-second-atom moment with 16,384 directed cells, using the monotone integrals for (1+v²)^(-1/2) and (1+v²)^(-3/2) times the exponential as in [the one-spike proof](ONE-SPIKE-STATIONARITY.md). Their difference is the numerator of the moment and the latter integral is its denominator. The Gaussian tail is bounded using a factor v/32≥1. The exact rational bound printed as a decimal is approximately 1.5745675; acceptance uses integer cross-multiplication, not floating arithmetic.

The work is written and replayed, not Lean-certified. The remaining stationary search is now bounded away from both zero-weight faces: □ = [1/8300,1/28] × [1/20000,1] before the stronger moment constraints (in particular y<a^(−4)). Next: obtain a rigorous exclusion of y near 1 or use directed integration over the compact rectangle to discard cells lacking F=R=0 or beating the one-spike witness. The near-equal-atom edge needs its own argument if interval subdivision is inconclusive.
