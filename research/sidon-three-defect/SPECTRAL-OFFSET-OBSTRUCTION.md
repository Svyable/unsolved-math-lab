# Spectral obstruction for exact stationary mean spacing

## Spec

Let (U_i)_{i∈Z} be a stationary process with uniform [0,1] marginals.
Write μ_k for the law of U_k−U_0. Assume the positive-gap law of the
randomly phased one-mark-per-cell model exactly equals the mean-spacing
target: the locally finite measure Σ_{k≥1} law(k+U_k−U_0) has density
min(x,1) on x>0. The conclusion below is a restriction on continuum
stationary models, **not** a Sidon bound or a proof that such a process
cannot exist (iid offsets are a control).

This attacks the all-scales part of the local carry problem without
duplicating the bounded LP or quadratic degree census.

## All scales force exact moments

Every μ_k is atomless: any atom would give a positive atom in the sum
(the only possible endpoints 0 or 1 of the offsets have zero marginal
probability). Let p_k be its mass on (0,1), and a_k its positive first
moment. The negative first absolute moment also equals a_k by stationarity.
On (0,1) only lag one contributes, forcing dμ₁(u)=(1+u)du on (−1,0).
Thus p₁=1/2 and a₁=1/6.

On (k,k+1), k≥1, the sum consists of positive lag k and negative lag k+1.
The mass equation is p_k+(1−p_{k+1})=1. The first moment about k is
a_k+(1−p_{k+1})−a_{k+1}=1/2. Consequently p_k=1/2 and a_k=1/6
for every lag. In particular E|U_k−U_0|=1/3 for all nonzero k.

## Orthogonal centered indicators

In L²(Ω×[0,1]) put F_i(v)=1_{U_i≤v}−v.
Uniform marginals give ||F_i||²=∫v(1−v)dv=1/6.
The squared norm of F_i−F_j equals E|U_i−U_j| by integrating the
squared difference of the binary indicators. Therefore (F_i) is an
orthogonal family, each vector with squared norm 1/6. Two consequences:

* For every m≥1, the expected integrated squared discrepancy of the offset
  empirical CDF on m consecutive cells is exactly 1/(6m).
* For each fixed v the centered threshold observable 1_{U_0≤v}−v
  has **absolutely continuous spectral measure** for the stationary shift.
  The integrated spectral measure over v has Fourier coefficients
  (1/6) at zero and 0 elsewhere, hence equals normalized Haar / 6.
  For any fixed Haar-null Borel set B, the squared norm of its spectral
  projection applied to the observable integrates to zero in v.
  This squared norm is continuous in v, since the threshold observables
  are continuous in L² by uniform marginals. Thus it is zero at
  *every* v. Linear spans of thresholds are dense among functions of
  a single offset, and the projection is continuous. Every centered
  L² function of one offset is therefore in the absolutely continuous
  spectral subspace. In particular, correlations between any two
  such functions at distant lags tend to zero.

This rules out exact periodic models and pure-point rotation models
(including quasiperiodic observables of torus translations). It does not
claim independence, control higher-order correlations, or exclude
continuous-spectrum stationary processes. The next question is whether
collision-free ownership forces any nonzero singular component for a
single-offset observable; that would contradict this criterion.

## Replay and scope

Run `node research/sidon-three-defect/spectral-offset-replay.mjs`.
197,778 exact grid-pair rows verify the integrated covariance identity;
434 finite rotations and IID product controls check the distinction.
The grid test is for the covariance bridge, not an experiment claiming
the continuum pair law on a finite grid. The continuum proof is written,
not Lean-certified. No publication, novelty, or general #30 bound claim.
