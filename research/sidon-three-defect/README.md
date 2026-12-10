# Beyond refining the Hou–Zhao certificate: an exact defect identity

## Baseline and scope

The [m=128, R=8, L=6 certificate](https://github.com/Svyable/erdos-30/blob/7a6e76d582aa4eb12bc9265c8654b1faea418239/research/hou-zhao-optimize/certs/cert_m128_L6_R8.json)
passes the repository checker and a separately written Python Fraction replay
of all 769 covering inequalities. The coefficient is strictly between
0.942837379248193 and 0.942837379248194, by squaring the rational endpoints.
This beats the coefficient in [Hou–Zhao v3](https://arxiv.org/html/2607.01169v3#S2),
not the current published public benchmark: [Tao's catalog](https://teorth.github.io/optimizationproblems/constants/5a.html)
lists a stronger symmetric certificate and the [Lean-verified Umans bound](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000029&version=1)
with coefficient 2√2/3. The latter is an upper bound on the Sidon constant,
not a lower bound on what all methods can achieve. The proposed optimality
of the smoothing framework is a separate claim.

## Exact identity for actual Sidon sets

Fix a feasible Hou–Zhao system with parameters a,b, b>0, and apply the
block-dilated nonnegative probability kernels K_r of width H to an
integer Sidon set A in [0,N−1] of size k. Write u_r=K_r*1_A and use
the weighted inner product ⟨u,v⟩=Σ_r λ_r Σ_j u_r(j)v_r(j).
Let Q be the endpoint weight system, M=||Q||²=N+bH−1, and P=⟨u,Q⟩≥k.
The averaged autocorrelation C has C(0)=a/H and is nonnegative.
Define the three nonnegative defects

    D = Σ_{d>0, d not in Δ(A)} C(d),
    V = ||u − (P/M)Q||²,
    B = P − k.

Here Δ(A) is the set of positive differences, not a multiset. Then

    M[1 + a(k−1)/H] − k² = 2MD + MV + B(2k+B).

Indeed Sidon gives at most one pair per positive difference, so the
energy upper bound has exact error 2D by evenness and total mass one
of C. Orthogonal projection gives M||u||²=P²+MV, and P=k+B.
This is an unpacking of the slack in the published proof, not a
priority claim or an improvement to its bound on its own.

## One exact target for beating the current coefficient

Take H=√(a/b) N^(3/4)+O(1) on admissible widths. For any sequence with
k=√N+O(N^(1/4)), write c_N=(k−√N)/N^(1/4). Along that sequence

    c_N = √(ab) − [N^(1/4) D + (N^(1/4)/2)V + N^(−1/4) B] + o(1).

Proof: divide the identity by 2N^(3/4). Its left side is √(ab)−c_N+o(1).
All three defects are nonnegative, so D,V=O(N^(−1/4)) and
B=O(N^(1/4)); the latter uses k∼√N. This also justifies discarding
B²/(2N^(3/4)) and replacing k/√N and M/N by 1.

For a fixed near-optimal symmetric certificate with coefficient γ,
a uniform lower bound η>γ−2√2/3 for the bracket on potential extremal
sequences would beat the registered coefficient. One can prove it
by a tradeoff between missing short differences, smoothed occupancy
and overshoot of the endpoint cover; trying to force one summand
positive in isolation is not required. The first concrete target is
to derive that tradeoff from a constraint on actual Sidon sets, not
from a feasibility relaxation for arbitrary densities. No such
uniform positive bound is established here.

## Fourier tiling lemma for the end strips

`FOURIER-TILING.md` proves a uniform tradeoff for the end strips of a
near-extremal set, with explicit constant `2/(3π) ≈ 0.2122`: if
`L, R ⊆ [0, h]` are Sidon sets of size `m` with disjoint positive
difference sets, then `Δ(L) ∪ Δ(R)` misses at least
`(2h+1)/(3π) − m + 1/2` values in `[1, h]`. At saturation the two end
strips are tight (`m² ≈ h_N`), so they miss `≈ 21%` of the short
distances in their range — a filling debt the middle must repay for
`D` to stay small. The constant is within 2.5% of the best possible
for any one-frequency argument (numerical Dirichlet scan in
`fourier_ledger.py`). This does **not** give a uniform lower bound on
the bracket: the middle can in principle repay the debt, and the
endpoint profiles alone cannot force a contradiction
(`ENDPOINT-REALIZABILITY.md`, commit `8563c26`). The sharp open step
is now the middle-fill question (§4 of that note): can the middle
simultaneously reach `≈ √N` points, realize `[1, H]` up to
`O(N^{1/2})` missing differences while avoiding the ends' spent
values, and keep the endpoint profile (see `FOURIER-TILING.md` §4,
and the companion `BULK-CLUSTER-BUDGET.md`)?

## Replay

`python3 ledger.py` exhausts Sidon subsets of [0,11] for two exact
kernel/weight systems and checks the full identity and signs (926
checks). `python3 fourier_ledger.py` verifies the Fourier tiling lemma
(Dirichlet scan; 14,914 exhaustive disjoint-difference pairs to
`h ≤ 15`; 2,030 exhaustive single sets to `h ≤ 12`; Singer sets
`p = 2, 3, 5, 7`; random pairs to `h = 5000`). `SidonDefect.lean` verifies the scalar step, Lean 4.33.1 +
Mathlib with warnings as errors, axioms propext and Quot.sound.
`FourierTiling.lean` is the Lean formalization of the tiling lemma —
see its header and `FOURIER-TILING.md` §5 for the build status.
The convolution, asymptotic reduction and passage from Theorem 2.1
are written, not Lean-checked here. No changes to the formalization
worker's branch, no submission, and no new Sidon bound claimed.
