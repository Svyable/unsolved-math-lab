# A radius-independent high-index reduction for eccentric annuli

**Status.** Written proof for review. The Lean module
[EccentricPolyaThin](../../formalization/lean/EccentricPolyaThin.lean)
checks the arithmetic implication from the three estimates in `Inputs`.
The spectral estimates and the passage to those inputs are written below.
This is neither a formal PDE proof nor a resolution at every index.

## Claim

Let Ω be the open unit disk minus a closed disk of radius 0 < r < 1
and center (d,0), |d| < 1−r. Use the Neumann Laplacian with
μ₀ = 0 and eigenvalues repeated with multiplicity. There are absolute
constants K and h★ > 0 such that

    (1−r²) μₖ(Ω) < 4k   if k ≥ 1 and either k ≥ K or 1−r < h★.

No minimum clearance relative to 1−r is required. The constants here
are ineffective. In particular the assertion leaves a finite set of
indices over a continuum of geometries. It does not suffice to check
a finite grid of shapes.

Put h = 1−r, x = √μₖ, V = h(2−h)x². Write N(x) for the number of
frequencies strictly less than x. Then N(x) ≤ k, even at a repeated
eigenvalue. Suppose 4k ≤ V. Necessarily x ≥ 2.

## 1. Two exterior estimates

**Disk subtraction.** Let D be the strict frequency count for the unit
disk. Restricting H¹ of the disk to the two pieces preserves total mass
and energy. The variational principle gives D(x) ≤ N(x)+D(rx).
By [Guo, Jiang, Wang and Yang, Theorem 1.1(1)](https://arxiv.org/abs/2412.14059)
in dimension two, the Neumann disk remainder has exponent
0.628966… + ε. Take an exponent 7/11. Passage to the strict convention
follows by approaching each frequency from below. Absorb the bounded
frequency region into a constant, obtaining

    |4D(t) − t² − 2t| ≤ C max(1,t^(7/11))   (t ≥ 0).

Thus V + 2hx ≤ 4k + 2C x^(7/11). Under the hypothesized violation,

    h x^(4/11) ≤ C,   hence   h³ x ≤ C³ x^(−1/11).                 (1)

The strict improvement on exponent 2/3 matters for this last limit.

**Angular trials.** Take h ≤ 1/2. By reflection assume d ≥ 0.
In polar coordinates about the hole center, on the half-circle
cos θ ≤ 0 the outer radius ρ = −d cos θ + √(1−d² sin²θ) lies
between 1−h² and 1+h. For a function of angle alone supported on
this half-circle and vanishing at the two ends, its mass weight is
(ρ²−r²)/2 ≥ h/4. Its energy weight is log(ρ/r) ≤ 4h.
Use the interval Dirichlet sines on this angular interval of length π
with positive integers n < x/4. Zero extension across the two rays
is in H¹ by the endpoint conditions. Every nonzero combination has
Rayleigh quotient < x², so k ≥ N(x) ≥ x/4−1.
Since k ≥ 1, x ≤ 8k. Together with 4k ≤ V ≤ 2hx² this implies
8hx ≥ 1 (in fact 4hx ≥ 1).

## 2. A mixed rectangle estimate

Use coordinates (s,t) in a centered rectangle of side lengths ℓ and 1.
Impose Dirichlet conditions at the s ends and Neumann conditions at
the t ends. For a density f let n(f,X) be the negative index of

    ∫ |∇u|² − X² ∫ f |u|².

The following order of choices is useful. There exists an absolute
0 < c ≤ 1 such that for any δ > 0, for sufficiently large fixed L,
for ℓ in [L,2L] and all affine f = a + bs + et sufficiently close to 1
in sup norm, one has

    4 n(f,X) ≥ aℓ X²/π + cℓ X      (X ≥ δ).                     (2)

The neighborhood of 1 may depend on L and δ. We prove (2), including
uniformity as X tends to infinity.

### 2a. One-dimensional phase estimates

On an interval I, consider −u″ − q u with affine real q. Its strict
negative index for Dirichlet ends is at least

    (1/π) ∫_I √(q₊) − C₀

for a universal C₀. This also gives the same lower bound for Neumann
ends by inclusion of form domains. For constant q use the exact spectrum.
Otherwise orient the interval so q is increasing. Work on q > 0, set
p = √q and τ = 2p³/(3q′), so dτ = p ds. Discard the part with τ < 1
at action cost ≤ 1, and impose Dirichlet ends on the retained interval.
If empty the bound is immediate. Write u = A sin θ, u′ = p A cos θ
for a zero-energy solution starting with θ = 0 at the retained left end.
Differentiation gives

    dθ/dτ = 1 + g sin(2θ),     g = 1/(6τ).

The phase error is bounded independently of interval, slope and energy.
Indeed g sin(2θ) = −(g/2)(cos(2θ))′ − g² sin²(2θ).
Integrate by parts, using the bounded variation of g and integrability
of g² on [1,∞). Sturm oscillation counts interior zeros, losing at
most one unit of phase divided by π at the right end. Extension by
zero of the retained Dirichlet trials proves the estimate on I.

We also use the more precise Neumann formula when q is positive on I.
Start with θ = π/2. In the original coordinate,
θ′ = p + (p′/(2p)) sin(2θ), so the accumulated phase differs from
∫ p by at most (1/2)|log(p_right/p_left)|. The strict index is

    ceil((θ_right − π/2)/π).

For clarity, the strict crossing convention follows by adding a real
spectral parameter λ to q and using the unscaled angle of (u′,u)
starting at π/2. Its right-end derivative in λ is
∫u²/(u′²+u²) with the denominator evaluated at the right end,
by the Wronskian identity. For λ sufficiently negative the right
angle lies between 0 and π/2. The Neumann crossings are π/2 + jπ,
j ≥ 0. Positive rescaling of the derivative preserves the intervals
between these levels and fixes each level, including at equality.

### 2b. High scaled frequency

It suffices to consider arbitrary sequences X → ∞ and f → 1 uniformly,
with L fixed and ℓ in [L,2L]. Let λⱼ be the eigenvalues of
−∂ₜ² − X² e t on the unit interval with Neumann ends and let F(z)
be its strict count below z. Separation and the Dirichlet lower
estimate in s give

    n(f,X) ≥ (1/π) ∫ ds ∫₀^∞ F(X²(a+bs)−u²) du − 2C₀ X.           (3)

Indeed only λⱼ < X² max_s(a+bs) need be used. Their number is ≤ 2X
eventually by comparison with the constant potential, and integration
in u sums the square roots of the positive parts.

Write A = a+bs, v = u/X and
P(v) = (X/π) ∫₋₁/₂^½ √((A+et−v²)₊) dt.
We claim uniformly in s,

    ∫₀^∞ [F(X²(A−v²)) − P(v)] dv ≥ 1/2 − o(1).                 (4)

On [η,1−η], for fixed 0 < η < 1/2, the positive-phase formula gives
F ≥ ceil(P−ε) for any fixed ε > 0 eventually. Here P/X converges
in C² to √(1−v²)/π and its derivative is bounded away from zero.
Consequently the integral of ceil(P−ε)−P over this interval converges
to (1−2η)(1/2−ε). To see this, subtract the mean from the periodic
sawtooth and use its bounded, absolutely continuous primitive.
Integration by parts after composition with P bounds the error by
a constant times sup 1/|P′| + ∫ |P″|/|P′|² = Oη(1/X).
On the remaining part up to √(max_t(A+et)) the error is bounded
below by −C₀ by 2a, on a set of length ≤ 2η+o(1). Beyond that
point both terms vanish. Let ε and η decrease to zero. This proves (4).

Integrating the action P by the quarter-circle identity in (3)
gives aℓ X²/(4π) exactly. The remaining gain is at least
ℓ X(1/2−o(1))/π − 2C₀ X. For L sufficiently large this proves (2)
along every such sequence for any c ≤ 1/(2π).

### 2c. Bounded scaled frequency

Set S(X) = ∑_{j≥0} √((X²−π²j²)₊). Then S(X) > X²/4 for X > 0
by strict left rectangle comparison with the integral. Moreover

    b₀ = inf_{X>0} (S(X)−X²/4)/X > 0.

The ratio is continuous, tends to 1 at zero and to 1/2 at infinity.
For the last limit, write S(X) = ∫₀^∞ ceil(√((X²−u²)₊)/π) du,
ignoring the measure-zero endpoints, and use the sawtooth argument
of (4) with e = 0, A = 1. The endpoint error is bounded by 1.

Fix c = min(1/(2π), b₀/π). On any sequence with X → X₀ ≥ δ finite,
ℓ → ℓ₀ and f → 1, comparison with the constant min f and the
explicit mixed rectangle spectrum give

    liminf n(f,X) ≥ ℓ₀ S(X₀)/π − (1 + X₀/π).

Here each transverse level loses at most one longitudinal integer.
For L large depending on δ this implies (2) with strict slack in
the limit. A contrary sequence f → 1 would have either a bounded
subsequence or one with X → ∞. This proves (2) with the stated
order of quantifiers.

## 3. Conformal cells with a uniform second-order error

Take d ≥ 0 by reflection. A disk automorphism z = (w+a)/(1+aw)
maps a centered ring s < |w| < 1 onto Ω for some 0 ≤ a < 1.
For example, choose the inverse automorphism (z−a)/(1−az) so that
d−r and d+r map to opposite numbers. The sum of their images is
nonnegative at a = 0 and negative as a tends to 1. The image circle
is symmetric about the real axis, hence centered at zero. In particular

    r = s(1−a²)/(1−a²s²),    h = (1−s)(1+a²s)/(1−a²s²).

Since 1−a²s² ≤ 2(1−a)+2(1−s), we have
(1−s)/(1−a) ≤ 2h/(1−2h) for h < 1/2.
Put H = −log s. Then H/(1−a) ≤ (2+o(1))h uniformly as h → 0.

Use log coordinates w = exp(u+iθ), −H < u < 0. The conformal
scale is

    F = (1−a²) exp(u) / |1+a exp(u+iθ)|².

In particular H max F ≤ (4+o(1))h since F ≤ (1+a)/(1−a).
First and second derivatives of log F are O(1/(1−a)) and O(1/(1−a)²)
respectively, by differentiation and |1+aw| ≥ 1−a. All constants
are uniform even when the gap to tangency vanishes much faster than h.

Use c from (2), choose δ = c/1024 and fix L as in that lemma.
Divide the log cylinder by constant-angle cuts into equal rectangles
of length ℓH and height H, with L ≤ ℓ ≤ 2L, using floor(2π/(LH))
pieces for sufficiently small h. Center and divide both coordinates by H.
For each piece take its center scale F₀ and put

    X = x H F₀,    W = ℓ X,    f = (F/F₀)²,
    Vᵢ = (X²/π) ∫ f = x² area(piece)/π.

The scaled gradient of log F is O(h), its Hessian O(h²).
Thus f = 1+O_L(h) and f is within O_L(h²) of its affine Taylor
polynomial on the entire rectangle. This is the reason for keeping
the linear term in (2). For small h we have

    ∑ W ≤ 8x,    ∑ Vᵢ = V,    Vᵢ ≤ 8hx W.

Indeed, the outer edge length in physical coordinates is
(1+O_L(h))ℓ H F₀ and these edges total 2π. Also X ≤ (4+o(1))hx
and Vᵢ/W = (1+O_L(h))X/π.

Impose zero traces along the two artificial ends of each rectangle.
In two dimensions the energy is unchanged by conformal coordinates,
while the mass picks up the squared scale. Thus the strict mixed count
is n(f,X). Extensions by zero of mixed trial spaces belong to H¹(Ω)
and their mass and energy add, since their interiors are disjoint.

For X ≥ δ subtract a uniform constant times h² from the affine Taylor
polynomial to obtain an affine minorant g, with 0 ≤ f−g ≤ C_L h².
The order of the negative indices is n(f,X) ≥ n(g,X).
Equation (2) applied to g gives, for a fixed B ≥ 0,

    Mᵢ = 4 n(f,X) ≥ Vᵢ + c W − B h² Vᵢ.

For X < δ use no trial functions, put Mᵢ = 0 and observe
512 Vᵢ ≤ c W from Vᵢ/W ≤ 2X. This discards modes only on cells whose
total area cost is controlled. In all cases M = ∑ Mᵢ ≤ 4 N(x) ≤ 4k.

## 4. Summation and contradiction

With 8hx ≥ 1, both kinds of cells satisfy

    c Vᵢ ≤ 8hx ( Mᵢ − Vᵢ + B h² Vᵢ + c W/256 ).

For kept cells use the gain and Vᵢ ≤ 8hx W. For skipped cells,
c W/256 ≥ 2 Vᵢ suffices since c ≤ 1. Add the inequalities.
Under a violation M ≤ 4k ≤ V, h x² ≤ V ≤ 2h x² and ∑ W ≤ 8x give

    c h x² ≤ 16 B h⁴ x³ + (c/4) h x²,
    hence c ≤ 32 B h³ x.                                        (5)

All cell estimates hold for 0 < h ≤ h₀ for some absolute h₀ ≤ 1/2.
Choose Y ≥ 1 with C < h₀ Y and 32 B C³ < c Y.
If y = x^(1/11) ≥ Y then (1) gives h y⁴ ≤ C and h ≤ h₀.
But (5) forces c y ≤ 32 B (h y⁴)³ ≤ 32 B C³, impossible.
Therefore every violation satisfies

    x < Y¹¹,     4k < Y²²,     2 < h Y²².

This gives the asserted K and h★. The strict inequalities also exclude
equality in Pólya outside that box.

## Limits and falsification checks

* At exponent 2/3 in the disk remainder, (1) would only bound h³x.
  Then (5) need not contradict it. The smaller exponent is essential here.
* Free cuts would reverse the variational comparison for the cells.
  Only the original circular boundaries have Neumann data.
* Replacing f by its minimum alone can cost order h V. That weaker
  approximation is used only at bounded scaled frequency in 2c.
* The limits in (4) concern the integrated count. A pointwise
  half-mode bonus is false at a transverse threshold.
* Neither the effective cutoff nor the remaining spectral comparisons
  for intermediate radii follow from this proof. Combined with the
  [small-hole argument](SMALL-HOLES.md), potential violations have
  radius bounded away from both 0 and 1, with relative eccentricity
  still allowed to approach 1.

## Formal scope

The core declarations are EccentricPolya.Thin.charge, thinBarrier,
rootCutoff, violationBox, conformalGap and uniformRegime. They check the finite addition and scale
argument, with strict endpoints. The algebraic distortion bound and final quantified implication are also checked.
The remaining analytic inputs in sections 1–3,
including the spectral interpretation of the partition, are external.
This manuscript should be independently refereed before promotion.
