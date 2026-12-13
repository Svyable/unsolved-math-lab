# A rank-six counterexample to Kovalev's lower Hardy bound

**Spec.** This addresses the lower half of [Kovalev, Hardy-type norms of matrices, v1, Conjecture 6.1](https://arxiv.org/html/2607.17373v1#S6) with its normalized trace pairing and its rank-two projection constant. Let c_n be the constant in (6.5). There is an explicit positive diagonal A in dimension 6 with ||A||_(H¹*) = 1 < c₆||A||_(H⁴). Padding the witness, with an explicit dimension-dependent normalization, gives counterexamples in every n ≥ 6. Neither minimality in n=3–5 nor the upper half is asserted here. **Prior art:** [Cinna Davis's proof](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/) already disproves the lower bound for all n ≥ 500001 with full-rank examples. The supporting functional and one-spike ansatz are from that proof; the improvement here is an exact small-dimension certificate and rank-preserving continuation. No priority claim.

**Backwards gap list.** Violate the bound via a diagonal supporting functional; cancel all dimension dependence; certify the resulting quartic by obtaining directed enclosures of two Gaussian integrals in dimension six. The statement below is mathematical analysis plus exact rational replay, not one end-to-end Lean theorem.

## 1. The normalized witness and zero padding

Put c=7/250, k=5, and b=√(c/k). Let G be standard Gaussian in dimension n≥6, R=√(G₁²+b²Σ_(j=2)^6 Gⱼ²), B=diag(1,b,b,b,b,b,0,…,0), and let D have coefficients dᵢ=E[BᵢᵢGᵢ²/R] for i≤6 and zero elsewhere. Values on R=0 can be assigned zero. Write m_n=E||G||. For every C, pointwise Cauchy–Schwarz gives

    tr(DᵀC) = E[(BG)·(CG)/R] ≤ E||CG|| = m_n||C||_(H¹).

The first equality uses sign symmetry (and integrability from the pointwise absolute bound); the last uses independence of Gaussian radius and direction. Equality at C=B gives ||D||_(H¹*)=m_n/n. Thus A=(n/m_n)D has unit dual norm. In particular, the dual calculation is against all matrices, not merely diagonal or zero-padded ones.

Independence and E Gᵢ⁴=3 give ||D||_(H⁴)^4=V(d)/[n(n+2)], where V(d)=(Σ dᵢ²)²+2Σ dᵢ⁴. By Kovalev (6.5), c_n⁴=8(n+2)m_n⁴/(π²n³), so (c_n||A||_(H⁴))⁴=8V(d)/π². The law defining the six nonzero diagonal entries does not involve later coordinates, and that last quantity is independent of n. This proves the padding step exactly, without taking an asymptotic limit.

## 2. A rational integral certificate in dimension six

The identity x^(-1/2)=(2/√π)∫₀^∞ exp(−t²x)dt for x>0, Tonelli, and the one-dimensional Gaussian integrals E exp(−sG₁²)=(1+2s)^(-1/2), E[G₁² exp(−sG₁²)]=(1+2s)^(-3/2) give

    d₁ = 2U/√π ; d₂=…=d₆ = 2bV/√π,
    U = ∫₀^∞ (1+2t²)^(-3/2)(1+7t²/625)^(-5/2) dt,
    V = ∫₀^∞ (1+2t²)^(-1/2)(1+7t²/625)^(-7/2) dt.

Consequently V(d)=16Q(U,V)/π² for Q(u,v)=(u²+c v²)²+2u⁴+(2/5)c²v⁴. Violation is equivalent to Q(U,V)>π⁴/128.

Drop the positive tails beyond t=20. On each interval [j/N,(j+1)/N] with N=512, each integrand is F(t²) for a positive log-convex F: log F is a sum of negative multiples of logarithms of positive affine functions. Thus F is convex, and Jensen bounds the interval integral from below by F(q)/N where q=(3j²+3j+1)/(3N²) is the exact interval mean of t². Each F(q) is the square root of a positive rational. With scaling M=10¹², integer sqrt of floor(M² times that rational) gives a directed lower bound in units of 1/M. This computation uses no Bessel functions and no floating-point acceptance test.

The exact sums in those units are 352009607633573 and 893442020888819. Dividing each by NM gives U>687518/10⁶ and V>1745003/10⁶. Q is increasing on the nonnegative quadrant. Substitution at those two rational lower endpoints beats (355/113)⁴/128 by

    2696234026993969601792146384240663 / 50952300312500000000000000000000000000 > 0.

Together with π<355/113 this proves the strict violation. The matrix A is explicitly defined above by convergent integrals; one does not need to assume a decimal approximation to any of its entries.

## Verification and next gap

Run `python3 research/hardy-matrix-upper/lower-dimension-six.py` for the exact enclosure and margin. [Lean arithmetic](lean/HardyLowerSix.lean) checks quartic monotonicity, the exact rational separation, the transfer of the bounds to the quartic, and the panel-mean algebra. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, warnings as errors. The expectations, full panel sum, and supporting-functional argument are not Lean-checked here. A floating scan in 3–5 found no smaller violation; it is not evidence of minimality. For a sharp dimension result the remaining target is the lower bound in 3, 4, and 5, or a smaller certified counterexample.
