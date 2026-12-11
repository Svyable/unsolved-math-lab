# HZ-native first-cell inverse obstruction (m=128)

Date: 2026-12-10 UTC. Research proof sketch, not Lean-certified or independently audited. Follow-up to PR #38 at 4a30d4fe2d0332cd8a0a436e536d4661b5c232e8. No novelty or improvement over the registered 2sqrt(2)/3 bound claimed.

## Target and scope correction

For a fixed feasible symmetric Hou–Zhao certificate with parameters a,b, put gamma=sqrt(ab) and H=sqrt(a/b) N^(3/4)+O(1), a multiple of grid size m. The three-defect identity in README.md implies that any sequence of integer Sidon sets A in [0,N-1] with k=sqrt(N)+(gamma+o(1))N^(1/4) has V=o(N^(-1/4)) and P/M~N^(-1/2). We attack that implication directly, without importing the Umaru inverse theorem (which assumes a different coefficient). Also, the matched modulus v=m_core(m_core-1)+1 with cardinality m_core forces k=sqrt(v)+O(1), not k=sqrt(v)+gamma v^(1/4). Thus the matched-modulus cyclic-defect lower bound cannot simply be combined with HZ saturation at N=v; a model-specific conversion is needed. The linear budget below avoids this mismatch.

## First-cell transfer

Use a grid of m cells, cell length t=H/m. The discrete block-dilated kernel K_r(j)=p_(r,floor(j/t))/t for 0<=j<H, zero otherwise. The left boundary Q_r(j)=w_(r,floor(j/t)) for 0<=j<LH (bulk 1, reflected at the right end of the convolution support [0,N+H-2]). These are the certificate's boundary weights, not a scalar aggregate Q(0). The precise convention is that of the repository HZ optimization README, covering sum_i p_(r,i) w_(r,q+i), and its three-defect identity. Fix any r with lambda_r>0 and p_(r,0)>0. Write F_N(j)=|A intersect [0,j]|. On the first cell 0<=j<t, exactly

    u_r(j)=p_(r,0) F_N(j)/t,
    Q_r(j)=w_(r,0).

Consequently

    sum_(0<=j<t) (F_N(j)/N^(1/4) - c_N)^2
       <= t^2 V / (lambda_r p_(r,0)^2 N^(1/2))
       = o(N^(3/4)),

where c_N=t(P/M) w_(r,0)/(p_(r,0)N^(1/4)) tends to

    c = sqrt(a/b) w_(r,0)/(m p_(r,0)).

The equality in the last estimate follows from t=Theta(N^(3/4)), V=o(N^(-1/4)). In any fixed interval [delta H/2,delta H] for 0<delta<1/m, the mean square residual is o(1); some j has F_N(j)/N^(1/4)>=c-o(1). Monotonicity gives the same lower bound at floor(delta H). Reflection gives the identical bound for the right strip (symmetric kernels and reflected Q). Diagonalize delta down to zero sufficiently slowly to obtain widths h_N=o(N^(3/4)) at BOTH endpoints, each containing at least (c-o(1))N^(1/4) marks. This is HZ-native; no renewal inversion is required. For contradiction only a lower bound is needed. The exact same proof works along subsequences.

## Linear microscopic budget (self-contained)

Let h_N=o(N^(3/4)) be the endpoint widths. Choose integer W with h_N<<W<<N^(3/4), W->infinity. Extend A by zero outside [0,N-1], let X_j count marks in [j-W+1,j] for j in [0,N+W-2], and mu=kW/(N+W-1). Sidon uniqueness gives the exact inequality

    sum_j X_j^2 = kW + 2 sum_(d in Delta(A), d<W) (W-d)
                 <= kW+W(W-1).

Hence

    sum_j (X_j-mu)^2 <= kW+W(W-1)-k^2 W^2/(N+W-1)
                      <= (1+o(1)) sqrt(N) W.

For k=sqrt(N)+O(N^(1/4)), the error above kW is at most O(W^2 N^(-1/4)+W^3/N), both o(sqrt(N) W). Also mu=o(N^(1/4)). Each endpoint cluster of size l_L or l_R lies in W-O(h_N) windows; the two sets of windows are disjoint for large N. If both counts are at least (c-o(1))N^(1/4), their centered squared contributions alone are >=(2c^2-o(1))sqrt(N)W. Thus necessarily 2c^2<=1. No perfect-difference-set hypothesis, matched modulus, or cut selection is used.

## Exact rational certificate comparison

Source pinned: https://github.com/Svyable/erdos-30/blob/7a6e76d582aa4eb12bc9265c8654b1faea418239/research/hou-zhao-optimize/certs/cert_m128_L6_R8.json. Its optimization README defines a=m sum lambda p^2 and b=1+(2/m) sum lambda(w^2-1). Recomputed from integer arrays, without rounding:

    a = 132254557469390834319930999218688 / 100000000000000000000000000000000
    b = 8603455307081380931149379697264388 / 12800000000000000000000000000000000

a~1.3225455746939083, b~0.6721449458657325, gamma~0.9428373792481931. For each of 8 rows the exact integer comparison 2 a w_(r,0)^2 > b m^2 p_(r,0)^2 passes; all lambda_r and p_(r,0) are positive. First row p_(0,0)=1151012873/10^12, w_(0,0)=74845576728/10^12, lambda_0=40409552/10^8. The endpoint mass c is approximately 0.7126066049873694 in row 0, vs 1/sqrt(2)~0.7071067811865475. All 8 rows yield c~0.712606605. Strict comparison is rational (no square root rounding). Replay below reproduces values and signs.

## Consequence and limitations

If the cited HZ block-dilation and three-defect setup are as stated, saturation at this particular certificate is impossible: the HZ-native first-cell transfer forces 2c^2>1, while linear Sidon uniqueness forces 2c^2<=1. In particular, the fixed certificate admits a strictly positive asymptotic coefficient deficit by contradiction: if no epsilon>0 existed, choose a sequence approaching gamma, violating the two conclusions above. Equivalently limsup (F(N)-sqrt(N))/N^(1/4)<gamma. This is a written proof candidate for strict nonattainment, not a new best bound: gamma exceeds the registered coefficient 2sqrt(2)/3 by about 2.83377e-5 and the proof here does NOT show a deficit of that size. It does not rule out saturation at the limiting Umaru coefficient, nor prove full-range Singer concentration gap. It does not assume endpoint mass equality across all kernels; only one positive row is needed. No inference of a universal HZ gap as grid size grows.

Next: independently audit the finite dilation/indexing and derive an explicit quantitative stability penalty (rather than merely existence of epsilon). For the registered benchmark the required penalty is >gamma-2sqrt(2)/3. The first-cell overrun is small; do not assume this penalty is achieved. Consider using several initial cells and the joint convolution constraints. Lean certification of the finite core remains queued, not performed here. PR #38 remains draft.

## Reproduction

Fetch the pinned JSON from the cited commit and run with Python 3 stdlib (exact Fractions):

```python
import json, sys
from fractions import Fraction as F
j=json.load(open(sys.argv[1]))
m=j['m']
l=[F(x,j['lambda_den']) for x in j['lambda']]
p=[[F(x,j['kernel_den']) for x in row] for row in j['kernels']]
w=[[F(x,j['weight_den']) for x in row] for row in j['weights']]
a=m*sum(z*sum(x*x for x in row) for z,row in zip(l,p))
b=1+F(2,m)*sum(z*sum(x*x-1 for x in row) for z,row in zip(l,w))
assert a>0 and b>0
for r in range(len(l)):
    assert l[r]>0 and p[r][0]>0 and w[r][0]>0
    assert 2*a*w[r][0]**2>b*m*m*p[r][0]**2
    print(r, float(a/b)**.5*float(w[r][0]/(m*p[r][0])))
print(a,b)
```

Observed: all eight exact inequalities pass (independent BigInt cross-products using the fetched JSON); the fractions displayed above are unreduced integer numerator/denominator pairs. No numerical sweep or Lean build claimed.
