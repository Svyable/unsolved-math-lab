# QN-28: Exact diamond risk and the optimal two-qubit-probe design

## Result

In the ideal finite-menu model of [QN-23](QN-23-ZERO-GAP-TANGENT.md), take two distinct nonorthogonal pure qubit probes with equal weights. Let c=|⟨ψ₊,ψ₋⟩|, so 0<c<1, and let C(c) be the sharp coefficient of √ε in the worst diamond distance from the identity at survival loss ≤ε. Then

    C(c) = 2(1+c)²/[c√(1−c²)]       for c≥c₀,

where c₀ is the unique positive root of c³+2c²+4c−1=0 (between 1/5 and 1/4). In particular **the |0⟩,|+⟩ menu has coefficient 6+4√2**. An unentangled input attains the leading coefficient throughout the stated range; the upper bound includes arbitrary ancillas. For c<c₀ the same expression is only a lower bound.

As a design problem, over **all two-probe identifying qubit menus**, including unequal weights with weights summing to one, the unique optimum up to unitary equivalence and relabeling has equal weights and **squared overlap 1/4**. The minimum coefficient is **6√3**. In contrast [QN-25](QN-25-GRAM-COVARIANCE.md) gives squared overlap 1/3 for the best Haar-average design. The two readouts select different geometries even for two calibrated probes.

## 1. The full tangent space and its calibration cost

Choose phases so ⟨ψ₊,ψ₋⟩=c and use the orthonormal sum/difference basis. There the probes have real coordinates (a,±b), with a²=(1+c)/2 and b²=(1−c)/2. Write σ_x, σ_y, σ_z for the Pauli matrices in that basis. Every traceless matrix preserving both probe lines is a complex multiple of

    L = σ_x+i c σ_y = [[0,1+c],[1−c,0]].

Indeed the probes are independent eigenvectors and the trace-zero condition makes their two eigenvalues opposites; the displayed L has eigenvalues ±√(1−c²) on them. Thus the entire QN-23 tangent cone has the form

    G(ρ) = κ(LρL*−(Kρ+ρK)/2) − i[H,ρ],
    K=L*L=uI−vσ_z,  u=1+c², v=2c, k=||K||=(1+c)²,
    κ≥0, H=h_x σ_x+h_y σ_y+h_z σ_z, h real.

The generator's drift is A=−κK/2−iH up to an irrelevant imaginary scalar. Put p=c√(1−c²). Against the real perpendicular probes (∓b,a), the diagonal drift rejection amplitudes are ∓κp and the h_y rejection amplitude is h_y at both probes. The h_x,h_z amplitudes are imaginary; their squares average to c²h_x²+(1−c²)h_z² because the two probe Bloch vectors are (±√(1−c²),0,c). Hence the equal-weight calibration budget is exactly

    Q(A)=κ²p² + c²h_x²+h_y²+(1−c²)h_z² ≤ 1.

## 2. Diamond upper bound with any ancilla

For a Hermiticity-preserving map the diamond norm is attained on a pure system–ancilla state, with ancilla dimension at most the system dimension ([Watrous, *The Theory of Quantum Information*](https://johnwatrous.com/wp-content/uploads/TQI.pdf), §3.3). For each such ψ the tangent output is Hermitian of trace zero. Its compression to ψ-perp is positive semidefinite: the only surviving term is the compressed positive jump contribution. Thus at most one eigenvalue is negative and its trace norm is twice the absolute value of that negative eigenvalue (zero if none). Bound its Rayleigh quotient against any unit vector η.

Fix η's phase so z=⟨η,ψ⟩ is real in [0,1]; all system operators below are tensored with identity. The negative Rayleigh quotient is at most κP(z)+2z√(1−z²)||H||, where P(z)=uz²+vz. In fact the dissipative contribution is

    κ[z Re⟨η,Kψ⟩−|⟨η,Lψ⟩|²] ≤ κ(uz²+vz),

using ||σ_z||=1. In the coherent term only the imaginary part of ⟨η,Hψ⟩ enters; removing the component zψ leaves a vector of norm √(1−z²). By the calibration ellipsoid and Cauchy–Schwarz, with q=min(c²,1−c²), the square of the negative Rayleigh bound is no greater than

    P(z)²/p² + (4/q) z²(1−z²).

At z=1 the right side is k²/p². For 0<z<1, factor

    [k²−P(z)²]/[z²(1−z²)]
      = [u+v/(1+z)] [u+v/z+k/z²]
      ≥ (u+v/2) · 2k = k(k+u).

The bound at z=0 is immediate. Therefore the diamond norm is at most 2k/p whenever 4 max(c²,1−c²)≤k(k+u). For c≤1/√2, cancellation by the positive factor 2(1+c) shows this condition is precisely c³+2c²+4c−1≥0. For c≥1/√2, k²≥4c² since (1+c)²≥2c. This proves the upper bound on the stated interval. The proof does not assume separability of the optimizing probe or witness vectors.

## 3. Attainment and optimal probe geometry

The pure dissipative tangent κ=1/p, H=0 has Q(A)=1 for either probe separately and hence for any weighting. On the second computational basis state e₁ (the top-eigenvalue state of K), it has output κk(|e₀⟩⟨e₀|−|e₁⟩⟨e₁|), of trace norm 2k/p. This is both an explicit product-input witness and a lower bound for every c and every weight. QN-23 realizes this tangent by exact channels at the required leading loss; [QN-24](QN-24-ALGEBRAIC-SECOND-TERM.md) controls the remainder.

The lower-bound function 2k/p has its unique minimum at c=1/2: the derivative of its logarithm is (4c−2)/[2c(1−c²)]. Its exact value there is 6√3, and the upper bound applies since 1/2>c₀. This already proves global optimality of the overlap over the whole interval, even where the exact distance coefficient is not yet known.

For uniqueness of weights, give ψ₊ weight w in (0,1) and ψ₋ weight 1−w. With h_x=h_z=0 the cost is w(h_y−κp)²+(1−w)(h_y+κp)². Setting h_y=(2w−1)κp gives cost 4w(1−w)κ²p². Choose κ to saturate this budget. The commutator contributes zero to the diagonal Rayleigh quotient on e₁, leaving a diamond lower bound 2k/[2√(w(1−w))p]. It is strictly greater than the equal-weight lower value for all w≠1/2. Zero weights, identical probes or orthogonal probes are not identifying and are outside the comparison; there is a nonidentity zero-loss channel in each such case.

## Sources and replay

[Lin–Li](https://arxiv.org/html/2611.40682v1) analyze this calibration setting, exhibiting dissipative cancellation and square-root risk. The exact ancilla-unrestricted diamond coefficient above and its two-probe design are the claims of this note, not the calibration exponent, the jump space in general, or experimental device performance. No priority or referee claim.

Run `node research/physics-counterexamples/two-probe-diamond.mjs`. It checks the probe normalization and rejection algebra on exact rational Pythagorean controls, the overlap gate and quotient factorization, and the exact squared coefficients 108 and 68+48√2. The proof of the general bound is written, not Lean-certified. The small-overlap exact curve and higher-dimensional diamond-optimal designs remain open here.
