# Directed exclusion of the large-second-atom Hardy strip

## Result

In the compact Hardy optimization from [Kovalev §6](https://arxiv.org/html/2607.17373v1#S6), normalize a two-atom positive-dust profile to (√s,1,√y). On the entire closed rectangle

    1/8300 ≤ s ≤ 1/28,     15/32 ≤ y ≤ 1,

the first necessary stationarity equation aP=2 is false: aP<2 everywhere. Consequently every remaining two-atom maximizer satisfies 1/20000<y<15/32, with the earlier dust bounds unchanged. This is a rigorous parameter-region rejection, not a global optimizer or a sharp constant.

## Spec and finite certificate

Use a=E[U], B=E[(1+U)/(1+yU)], U=t², under density proportional to

    f(t)=exp(−s t²/2)(1+t²)^(−3/2)(1+y t²)^(−1/2),

and P=1+yB²+s(1+a)². The backward target is a rational upper bound below 2 for aP on each cell. Both a and B decrease in s and y: raising a parameter tilts the probability measure by a positive decreasing function of U, so the expectation of any increasing function decreases by the covariance inequality. For B there is also the pointwise decrease of its integrand (1+U)/(1+yU) in y, which only helps.

Therefore on [s₋,s₊]×[y₋,y₊] it suffices to bound a,B at the one lower-left corner. If A,C bound them above at this corner, the entire cell satisfies

    aP ≤ A[1+y₊ C²+s₊(1+A)²].

Start with the displayed rectangle and bisect any unresolved cell, splitting s when seven times its width exceeds the y width and y otherwise. Endpoints and splits are exact rational operations. A cell is rejected only by a strict integer cross-multiplication at the displayed inequality. Directed replay accepted all 221 leaves (441 cells, depth 18), with smallest certified margin greater than 1.55×10⁻⁵.

## Directed moment enclosure

Use t∈[0,1024]. The mesh uses spacing 1/1536 on [0,2] and doubles it with each successive dyadic annulus. There are 16,897 grid nodes. Each of f(t) and f(t)(1+t²)/(1+yt²) is decreasing, so endpoint rectangles give a lower normalizer and upper B numerator. On [l,r], upper bound the a numerator by f(l)∫_l^r t²dt. All square roots use integer lower and strict upper endpoints. For exp(−x) at x<60 with N=2²⁰, use the lower/upper enclosures (1−x/N)^N and (1+x/N)^(-N), respectively, rounded outward through repeated squaring. At x≥60, simply use [0,10⁻¹⁸], since e>2 and 2⁶⁰>10¹⁸. The numerator integrands are bounded by exp(−s t²/2) on the tail; multiplying by t/1024 before integration bounds each omitted tail by e^(−s·1024²/2)/(1024s)<10⁻¹⁵ on the whole rectangle. Discarding the positive tail of the normalizer gives a valid lower bound.

## Replay and next gate

Run `node research/hardy-matrix-upper/two-atom-high-overlap-grid.mjs`. Arithmetic is exact BigInt; the written analytic enclosures justify the replay. It is not a Lean certificate. The next gate is to use more accurate directed integration on smaller y and certify the **second** residual without subtracting 1+a−B: compute J=E[U(1+U)/(1+yU)] directly and compare J with aB³ on the F=0 locus. The present strip required only F and no near-zero residual cancellation.
