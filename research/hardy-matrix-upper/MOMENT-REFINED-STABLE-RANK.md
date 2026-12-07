# Moment refinement: stable rank six uniformly, three in large dimension

The upper matrix Hardy inequality in [Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6) holds under any of these conditions on its H₁ operand B:

| Matrix dimension | Sufficient stable rank of B |
|---|---:|
| All n≥3 | 6 |
| n≥9 | 5 |
| n≥16 | 4 |
| n≥120 | 3 |

Stable rank means Frobenius norm squared divided by operator norm squared. There is no restriction on the other operand; the thresholds permit rank deficiency. The uniform statement has a short analytic proof following the gamma envelope; the three dimension-dependent statements use exact rational covers of a two-dimensional region. No claim on the remaining spectra or priority.

## Bounding the transported second moment

Use the notation and sufficient inequality (*) of [GAMMA-ENVELOPE.md](GAMMA-ENVELOPE.md). In particular q=1/n, w is the normalized squared norming spectrum, m=max wᵢ, s=Σwᵢ², t=Σwᵢ³, v=t−s², L=(1+2s)², M=L+4v, and βᵢ=wᵢ(1+2wᵢ)²/M. Write s_B=Σβᵢ². Regard W=wᵢ with probability wᵢ, so that E W=s and Var W=v. For f(x)=x(1+2x)⁴,

    s_B = E f(W)/M².

For 0≤x≤m, expansion after the linear term at s gives

    f(x) ≤ f(s)+f′(s)(x−s)+C(m,s)(x−s)²,
    C(m,s)=8+24(m+2s)+32(m²+2ms+3s²)
             +16(m³+2m²s+3ms²+4s³).

Indeed the divided difference after the linear term for each monomial of degree k≥2 is Σ_{j=0}^{k−2}(j+1)x^{k−2−j}s^j, with nonnegative coefficients. Bound x by m. Taking the expectation, using f(s)=sL² and M²=L²+8Lv+16v², yields

    s_B−s ≤ [(C−8sL)v−16sv²]/M².

The Cauchy-cosine term in (*) is at least 8v/M since log(1+x)≥x/(1+x). Hence

    s_B−s−2 log(M/L) ≤ D(m,s)v/L²,
    D(m,s)= C(m,s)−8(1+s)L
          =24m+32m²+16m³ + (8+64m+32m²)s
           +(32+48m)s²+32s³.

For the last step use M≥L and D≥0. Thus the useful contribution of v is substantially smaller than a direct secant bound that drops the cosine improvement.

## Scalar condition and dimension-free proof

For δ=s−q≥0, integration of the convex function 2/(1+2u) over [q,s] gives

    log((1+2s)/(1+2q)) ≥ 2δ/(1+s+q).

The variance obeys both v≤s(m−s) (since W²≤mW) and

    v = E(W−q)²−δ² ≤ m Σ(wᵢ−q)²−δ² = (m−δ)δ.

The scalar spectrum δ=0 has v=0 and meets (*). For δ>0 it suffices that

    [D(m,s)/(1+2s)⁴] · min(m, m−s+q, s(m−s)/(s−q))
          ≤ (1−s−q)/(1+s+q).                        (†)

If max βᵢ≤1/6 then m≤1/6: the largest βᵢ equals m(1+2m)²/M, which is at least m. In (†), use m in the minimum and q≤s on the right. It suffices that

    (1−2s)(1+2s)³ − mD(m,s) ≥ 0.

The subtracted term grows with m, so use m=1/6. The resulting polynomial is

    P(s)=14/81 + (20/27)s − (20/3)s² − (64/3)s³ −16s⁴.

It is concave on [0,1/6], with endpoint values 14/81 and 0. This proves nonnegativity on the whole interval, and thus the uniform stable-rank-six bound. The same proof works whenever the particular H₄ norming spectrum satisfies m≤1/6, without a separate requirement on B.

## Exact dimension-dependent cover

For stable rank R and q≤Q=1/N, use the domain

    0≤m≤1/R,  m²≤s≤m,
    m(1+2m)² ≤ (1/R)(1+4s+4ms).

The last restriction is necessary because M≤1+4s+4ms and the largest β is at most 1/R. Replacing q by min(Q,s) in (†) only makes the inequality harder: its right side decreases while both q-dependent entries in the minimum increase for q<s. Where q can reach s, omit the third term in the bounding minimum until the denominator is bounded away from zero.

A dyadic box is pruned only if it misses the displayed domain by elementary endpoint bounds. On a surviving box set qᵤ=min(Q,s_hi). Bound the coefficient by D(m_hi,s_hi)/(1+2s_lo)⁴, the variance ratio by the minimum of m_hi, m_hi−s_lo+qᵤ and (when s_lo>qᵤ) s_hi(m_hi−s_lo)/(s_lo−qᵤ). Bound the right side by (1−s_hi−qᵤ)/(1+s_hi+qᵤ). This certifies every point in a box before it is accepted. The cases (R,N)=(5,9),(4,16),(3,120) accept 48, 71, 163 boxes respectively, reaching depths 6, 7, 11; no unresolved box remains.

Replay: `node research/hardy-matrix-upper/moment-refined-stable-rank.mjs`. The manuscript argument and the small exact checker complement the older gamma-envelope certificate; these new sufficiency bounds are not yet Lean-checked. The full upper bound remains open.
