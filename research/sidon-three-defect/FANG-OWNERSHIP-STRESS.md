# Fang block law: endpoint ownership stress test

Status: exact finite arithmetic and written identities only. No new bound, no Lean certification, no submission. Target remains a fixed epsilon > 0 uniformly below 2 sqrt(2)/3 for Erdős #30; the D-gap and inverse completeness must both be supplied.

Sources: Fang, Hexagon 2612.01079v1, Dec 10 2026, §2 (AI-assisted, human verification not claimed), https://hexagonmath.org/2612.01079v1 ; PR #29, MIDDLE-MULTISCALE.md and BULK-CLUSTER-BUDGET.md.

Fang's exact block subfamily uses m blocks of length L=m^2(m-1)+1, m independent uniformly chosen marks per block, N=mL, K=m^2. The expectation at 1<=d<=L is 1-d/L^2, and at L<=d<N is (N-d)m^2/L^2. This follows by counting same-block and different-block pairs using probabilities m(m-1)/(L(L-1)) and m^2/L^2. All averaged caps hold. They do not hold pointwise for a non-Sidon support member.

At m=2 all 100 support members were enumerated: 66 non-Sidon; 16 zero strict holes on [1,1] after splitting off the first and last mark, 14 both. At m=3, L=19, the support member A=(2,10,12,35,37,38,42,45,51) has no three-term AP. Split into first two, middle five, last two. The internal pair differences are all distinct; their union contains [1,8]. Yet there are eight repeated distances, all with cross ownership. In particular 12-10=37-35=2. This is not a sample from the specific sphere construction of Theorem 2.3, nor an asymptotic saturation counterexample. The endpoint span condition and scale separation are not established by this finite test.

For any partition let I(d) count same-component pairs and X(d) different-component pairs. R=I+X. Pointwise binom(R,2)=binom(I,2)+I X+binom(X,2). The three sums are 0,5,3 in the witness. Cover-zero and internal uniqueness fail to enforce cross ownership. The exact necessary condition is I(d)+X(d)<=1, not merely disjoint internal supports. This identity alone is not a quantitative gap theorem.

Missing-difference audit: Fang Theorem 2.4 controls S_q=sum of the squares of the first floor(K/2) missing multiples of q in quotient units. The existing short-hole D cost in PR #29 is N^(1/4) times sum of normalized triangular weights (1-d/H)_+/H over missing d. Both use the missing support for genuine Sidon sets; they are not merely a rescaling of one statistic. For q=1, if the mth missing distance is <= theta H with theta<1, the triangular cost is >= N^(1/4) m(1-theta)/H. For H of order N^(3/4) and m of order sqrt(N), this is a positive constant. For q>1 the corresponding physical cutoff is q h_m. The converse from a small set of weighted holes to a second-moment bound is not automatic. Fang Theorem 2.5's D=(K/2-M)_+ is a shortage of missing distances in a prescribed window, not the repo's weighted missing-difference cost. The exact normalized HZ inverse-profile D adapter remains open.

Next lemma: force a uniform positive weighted hole or collision cost in the genuine saturation profile, or prove that zero holes plus all pointwise ownership constraints excludes that profile. Do not claim a gap from this finite test. Do not import an inverse completeness theorem not independently established.

Replay: python3 research/sidon-three-defect/fang_ownership_replay.py.
