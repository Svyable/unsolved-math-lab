# Where else could the split-tail sandwich apply? (scan of open Erdős problems)

Status: exploratory review artifact, 2026-12-07. Nothing here is a proof, and no problem is claimed solved.
Labels: **verified-from-source** = statement read from the problem page on erdosproblems.com (fetched 2026-12-07);
**self-checked** = elementary algebra checked by hand plus random numerical tests; **floating-point experiment** =
non-certified numerics (root enclosures are Arb balls, quadrature is not certified).

The move being transferred is the one in [`../hardy-matrix-upper/ALL-DIMENSIONS.md`](../hardy-matrix-upper/ALL-DIMENSIONS.md)
(registered in Svyable/eponym as the "Hardy split-tail sandwich"): a sharp ratio ≤ 1 uniform in a size parameter n;
split the weight vector into a head (max entry m) and a tail summarised by two statistics (mass S and second moment Q);
bound numerator and denominator by n-free comparisons in those statistics; close the resulting 2-D strip by a finite
certified box cover; handle the ends and small n separately.

## Search

* erdosproblems.com tag pages `analysis` (81), `polynomials` (28), `probability` (16), `distribution` (2), plus a keyword
  pass over all 1221 problem statements from the `/range/` pages. Statuses come from the site's public data file
  (teorth/erdosproblems `data/problems.yaml`), because the static HTML does not show status.
* google-deepmind/formal-conjectures `FormalConjectures/ErdosProblems` (read-only clone): 530 files tagged
  `research open`; grep for `∫`, `Polynomial ℂ/ℝ`, norm inequalities gave 509, 620, 878, 995, 996, 1002, 1038, 1044, 1184.
  Nothing there beyond the site's list.
* Several statements that would have fit very well are already settled per the site: #395 and #498 (Littlewood–Offord
  type, proved), #225 (∫|f| ≤ 4, proved by Kristiansen and Saff–Sheil-Small), #230 (disproved), #1153 (proved).

## Ranked candidates

| # | Statement (verified-from-source) | Site status | Fit | Main risk | Feasibility |
|---|---|---|---|---|---|
| [114](https://www.erdosproblems.com/114) | If p is monic of degree n, is the length of {\|p(z)\|=1} maximised by z^n−1? | falsifiable ($250) | Best. Tao [arXiv:2512.12455] proves it for n ≥ N₀ and says all constants are effective but unoptimised (Remark 1.3). He measures deviation from z^n−1 by two statistics, the dispersion ‖p‖₁=Σ\|ζ\| over critical points and the origin repulsion ‖p‖₀=n\|1+p(0)\|^{1/n} (plus ‖p‖₂=Σ\|ζ\|²), with heuristic ℓ ≈ ℓ(p₀) − c‖p‖. Most critical points sit near 0 (a spike) and at most ‖p‖₁/r lie outside D(0,r) (a short tail). The gap is the middle range of n between the certified small-n checks and Tao's N₀. | Tao's N₀ may be astronomically large. His proof has many regimes, so making it explicit is real work. The small-n certificates posted on the forum (n ≤ 14, MendozaLab) have open issue reports. The extremiser is equidistributed, so only the architecture and the head/tail bracket transfer, not the gamma comparison. | Medium-low, high payoff |
| [1038](https://www.erdosproblems.com/1038) | Inf and sup of \|{x∈ℝ : \|f(x)\|<1}\| over monic f with all roots real in [−1,1]. | open (sup = 2√2 known) | The near-extremal measure in the forum is literally a spike plus a diffuse tail, Aδ₋₁ + f(y)dy on [0.804,1]. Certified box covers are already the tool in use (forum: inf ∈ [1.828, 1.8344], certified claims, not refereed). Jensen comparisons are already standard (EHP, Tao). | Very crowded: 142 comments, 3 proof claims and a Darvas–Peng–Tao manuscript. The functional is a log-potential sublevel measure, not a two-norm ratio. The posters attribute the remaining 0.0064 to support localisation, not to the tail. | Low marginal value |
| [1131](https://www.erdosproblems.com/1131) | min over nodes of I=∫₋₁¹Σ_k l_k(x)² dx. Is min I = 2 − (1+o(1))/n? | open | Spectral form: I = ‖V⁻¹‖_F² with V_{kj}=p_j(x_k) (orthonormal Legendre). I checked this numerically at n=4,5,7 against 2−2/(2n−1); the forum already notes the Hilbert–Schmidt reading. | The evidence points to the answer "no": Brutman–Toledano numerics give c≈1.094, certified d_n through n=10 are on the forum, and a disproof claim has been posted. The sandwich proves sharp bounds; it doesn't build counterexamples. | Low |
| [1045](https://www.erdosproblems.com/1045) | Max of Δ=∏_{i≠j}\|z_i−z_j\| when all \|z_i−z_j\|≤2. Is it the regular polygon? | open | An explicit constant uniform in n (for odd n, is lim max Δ/n^n = e^{π²/8}?). | The extremiser is the regular polygon, with no spike or tail. The even-n case is already disproved (Cambie et al.). | Low |
| [509](https://www.erdosproblems.com/509) | Can {\|f\|≤1} (f monic) be covered by discs whose radii sum to ≤ 2? | open | A sharp constant (2) uniform in degree; best known 2.59 (Pommerenke). | No two-statistic structure is visible. It's a covering problem. | Very low |

The fit is best for spectral or matrix inequalities and Gaussian/Rademacher averages of weight vectors (the Hardy
setting), because there two different functionals of one weight vector are both monotone in (max, mass, second moment).
Among *open* Erdős problems the only strong structural match is #114, and only in its Tao-style
near-extremal regime: there, what the sandwich buys is an **n-free head/tail bracket in two deviation statistics**, which is what an explicit N₀ needs.

## Best target: #114, first lemma (self-checked)

Let p be normalised (Σζ = 0 over the n−1 critical points, p(0) ≤ 0 real) and ψ = p''/p' = Σ_ζ 1/(z−ζ).
Fix r > 0, head F = {ζ : |ζ| > r} (so |F| ≤ ‖p‖₁/r by Markov, Tao (1.8)) and tail N = {ζ : |ζ| ≤ r}.
Because Σ_N ζ = −Σ_F ζ, for every |z| > r:

    ψ(z) = |N|/z + Σ_{ζ∈F} [ 1/(z−ζ) − ζ/z² ] + R_N(z),
    |R_N(z)| ≤ Q_N / (|z|² (|z| − r)),   Q_N = Σ_{ζ∈N} |ζ|² ≤ r ‖p‖₁.

(Proof: 1/(z−ζ) = 1/z + ζ/z² + ζ²/(z²(z−ζ)); sum over N and use the balance.) The error is n-free and is controlled by
the tail's second moment, with the tail's first moment pinned to the negated head sum. It plays the role the pinned (S, Q)
play in the Hardy proof. A random test over 5000 configurations (n ≤ 80, up to 5 head points) gave
max |ψ − main| / bound = 0.997.
The next step, *not done*, is to feed this into Fryntov–Nazarov/Tao's area formula ℓ = 2∫_E |p'| − ∫_E |pφ| ψ/φ dA
and get a deficit lower bound ℓ(p₀) − ℓ(p) ≥ c₁‖p‖₁ + c₀‖p‖₀ − (explicit error), uniformly in n ≥ N₁, as a box cover in
(‖p‖₁, ‖p‖₀) after scaling. Before that, someone should audit Tao's paper for every "sufficiently large n" and see how large N₀ actually is.

## Experiment: is the deficit/‖p‖ ratio bounded below uniformly in n? (floating-point experiment)

Length via ℓ(p) = ∫₀^{2π} Σ_{p(z)=e^{iθ}} 1/|p'(z)| dθ, roots by Arb (`python-flint` `acb_poly.roots`, precision
26n+256 bits), Gauss–Legendre in θ with the substitution θ = π ± v^n near the critical value and dyadic panels.
Validation: matches the closed form ℓ(z^n−1) = 2πΓ(1/n)/Γ((n+1)/2n)² (a Beta integral) to ≤ 4.2×10⁻⁷ for n ≤ 32
(`closed_form_check.py`); ℓ(z^n−1) − 2n = 2.9156, 2.8427, 2.8073, 2.7956 for n = 8, 16, 32, 48, approaching
4 log 2 ≈ 2.7726, consistent with Tao's Theorem 1.1(iii).

Deficit ratio D/‖p‖ with D = ℓ(z^n−1) − ℓ(p), at a = 0.5 (`run_8_16_32_hp.txt`, `run_48.txt`):

| family | n=8 | 16 | 32 | 48 |
|---|---|---|---|---|
| A: critical points ±a (Tao 1.13) | 2.072 | 2.008 | 1.993 | 1.991 |
| B: p(0) = −1−(a/n)^n (Tao 1.14) | 1.821 | 1.912 | 1.956 | 1.967 |
| C: 4 critical points on radius a | 2.179 | 2.039 | 2.006 | 1.999 |
| AB: both perturbations | 1.591 | 1.708 | 1.812 | 1.857 |

Random spike+tail configurations (2–5 head critical points in a disc of radius ≤ 1.5, random origin repulsion;
`exp3.py`, recorded runs at 384-bit precision): min D/‖p‖ = 1.329 at n = 16 (47/60 runs converged to 10⁻³) and
1.598 at n = 32 (29/40 converged). The unconverged runs are excluded, not counted as passes.
Two n = 16, a = 1 runs returned NaN (root isolation failed) and are unresolved.

Reading: in every resolved case D > 0, D/‖p‖ stays in [1.33, 2.30], and the worst families *improve* with n.
That is the qualitative shape a dimension-free two-statistic bracket needs (monotone above a cutoff). The deficits are
sub-additive (AB is below A+B), so the bracket must be jointly, not separately, affine in (‖p‖₁, ‖p‖₀), as in the Hardy
strip. This is evidence for the fit, not a proof of anything; the sampled families are a tiny slice of normalised
polynomials, and the quadrature is not certified.

Replay: `pip install python-flint numpy`, then in `exp114/`: `python closed_form_check.py`, `python exp2.py 8 16 32`,
`python exp2.py 48`, `python exp3.py 16 60`.
