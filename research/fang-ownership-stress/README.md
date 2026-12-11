# Fang adversarial audit: what endpoint ownership actually tests

2026-12-10. Erdős problem #30. Research-only: written reasoning and executed exact finite replay; no improved Sidon coefficient, no certification or novelty claim. Claim: audit the balanced-block law of Fang and the endpoint-only diagnostic, not the whole inverse-completeness theorem.

Sources:
- Chengyi Fang, Difference constraints, rigidity, and windows for finite Sidon sets, Hexagon 2612.01079v1, 10 Dec 2026, pp. 2–6, https://hexagonmath.org/pdf/2612.01079v1. Source metadata explicitly says no human verification.
- Our D definition: research/sidon-three-defect/README.md at 23ba6c5b8003018755d3033e6b21acdb773101ec, https://github.com/Svyable/unsolved-math-lab/blob/23ba6c5b8003018755d3033e6b21acdb773101ec/research/sidon-three-defect/README.md. Fourier tiling note same head. Do not silently import the signed cyclic defect in PR #38 or assume its equality to D.

Target remains one fixed epsilon>0, all sufficiently large N, h(N)<=sqrt(N)+(2sqrt(2)/3-epsilon)N^(1/4). A profile-class D-gap AND inverse completeness at the benchmark are needed. This audit does not prove either.

## 1. Exact family, not a pointwise Sidon construction

Fang's explicit equal-block subfamily (p.3): m>=2, L=m^2(m-1)+1, N=mL, K=m^2. Independently and uniformly select m sites in each of m consecutive blocks of length L. Every supported set has K elements. Write r_A(d) for the number of positive-difference pairs at d. Pair probabilities within and between blocks are u=m(m-1)/(L(L-1))=1/(mL), v=m^2/L^2. Counting the pairs of sites separated by d gives E r_A(d)=1-d/L^2 for 1<=d<=L and (N-d)m^2/L^2 for L<=d<N. The two agree at L and never exceed 1. This is a law, not a claim that each draw satisfies the caps. Its size gain is m/2+O(1), not the benchmark coefficient 2sqrt(2)/3.

Exact enumeration m=2, L=5, N=10, K=4: 100 equiprobable sets, 66 non-Sidon, sum of collision counts C(A)=108. E r(d) at d=1,...,9 is (24,23,22,21,20,16,12,8,4)/25. All nine averaged caps hold. C(A)=sum_d binom(r_A(d),2) detects the repeated differences that the average ignores. All 29 non-Sidon draws with both endpoint strips of width 2 occupied fail the strong endpoint diagnostic below.

## 2. Explicit failure of a weakened ownership test

The exact endpoint-cover machinery from the live proof effort was not located in this audit. Define a transparent diagnostic O_H, not a substitute for that machinery: E=A intersect ([1,H] union [N-H+1,N]); both strips nonempty; every pair touching E has a difference occurring exactly once among ALL pairs of A. Strengthen by r_A(d)=1 for all 1<=d<=H. We test this conjunction, not the complete asymptotic profile class or all cover-zero constraints.

For m=3, L=19, N=57, K=9, H=4, the supported draw

    A = [4,10,13,24,28,29,45,55,57]
    E = [4,55,57]

has exactly three sites in each block. Every endpoint-incident positive difference has multiplicity one globally. Each of 1,2,3,4 has multiplicity one. But r_A(16)=2 via (13,29),(29,45); all other present differences are unique. Thus this test cannot distinguish this draw from a genuine Sidon set. In particular every kernel supported on positive offsets at most 4 gives both zero true missing defect and zero signed defect on the draw. This is a finite counterexample to local ownership plus short-window perfection as a standalone Sidon detector; no claim of matching the macroscopic limiting endpoint profiles. The set passes O_H, not a purported full endpoint-ownership implementation.

In the same m=3 law a second witness [3,5,6,28,33,34,43,47,54] has both endpoints occupied, O_4, and every short difference present, but repeated d=1 and d=28. Merely replacing uniqueness in the short window by occupancy is weaker still.

## 3. Exact D normalization audit

For nonnegative even autocorrelation C, the HZ missing defect from our note is

    D_HZ(A)=sum_{d>0:r_A(d)=0} C(d).

For arbitrary A the energy identity uses signed slack

    D_signed(A)=sum_{d>0} C(d)(1-r_A(d))
              =D_HZ(A)-sum_{d>0} C(d) max(r_A(d)-1,0).

It equals D_HZ on a Sidon set, not in general. The averaged constraints ensure E D_signed>=0, not that any sample has small true D_HZ or no collisions. This is a precise hypothesis-transfer failure: a signed two-point statistic cannot be treated as the nonnegative missing term outside pointwise Sidon.

Fang's Theorem 2.5 instead defines D_F=max(k/2-M,0), M=#{1<=h<=H: qh missing}. This is a deficit of a missing-count threshold; larger D_F means fewer missing differences. Theorem 2.4 uses the second moment of the first floor(k/2) missing multiples. Neither is HZ D under a change of units. They use the same missing indicator but a different cutoff, weighting and direction. With fixed q, H<=C0*k, an HZ autocorrelation bounded below by c/H_smooth on [1,qH] gives M<=H_smooth*D_HZ/c. If H_smooth=Theta(N^(3/4)) and N^(1/4)D_HZ->0, then M=o(sqrt(N)) and D_F/k->1/2 when k~sqrt(N). Fang's inverse estimate for positive quarter-power gain only excludes M near k/2, so by itself does not contradict D_HZ-small. It can be useful as a residue-class sieve but no new coefficient follows without an additional implication.

## 4. Why the original block law is not a benchmark profile adversary

Uniform marginals are m/L=Theta(m^(-2)). For a fixed-width-scale strip H=O(m^2), the expected occupancy is O(1), while the proposed benchmark profile requires Theta(m) endpoint marks at the microscopic width Theta(sqrt(N)). Markov gives probability O(1/m) of at least c*m marks in that strip for any fixed c>0. Thus the unconditioned law does not concentrate on the profile class. Conditioning on rare endpoint events does not automatically preserve averaged caps.

There is a stronger written diagnostic (not Lean-certified): uniformly for integer 1<=d<=C0*m^2 with fixed C0>0, r_A(d) converges in distribution to Poisson(1). For each fixed j, its factorial moment sums over j ordered distinct edges of length d. The site graph of length-d edges has max degree two and no cycles (components are paths); j disjoint edges have N^j(1+o(1)) placements, with joint inclusion probability (m/L)^(2j)(1+O_j(1/m)) uniformly across the block memberships, from falling factorial ratios. Their contribution tends to 1 since N*(m/L)^2->1. Configurations with c<j connected path components have O_j(N^c) placements, j+c distinct sites, and probability O_j((m/L)^(j+c)), giving O_j(N^((c-j)/2))=o(1). This counts each finite ordered edge pattern with constants independent of d. Factorial moments tend uniformly to 1. Applying the finite Bonferroni upper/lower bounds for P(r=0) and then increasing the truncation yields uniform convergence to exp(-1). In particular the expected true hole count at a microscopic cutoff H=floor(C0*m^2) is (exp(-1)+o(1))H. It is macroscopic in sqrt(N) units, unlike the required o(sqrt(N)) holes. This is a statement in expectation, not concentration or impossibility of rare special draws.

## 5. Consequence and next gap

- The exact small witness kills the standalone local diagnostic, even when short-window coverage includes multiplicity-one.
- It does not kill the actual D-gap/profile-class conjecture. An adversarial family must meet the joint scaling, endpoint masses, middle count, short-hole asymptotics and actual cover constraints; the unconditioned Fang law misses that test and has excess coefficient only 1/2.
- Do not strengthen a cover algorithm just to reject this non-profile draw. First pin the full cover predicate and identify which of its constraints excludes the witness; then seek a profile-matched adversary. Fang's weighted-three-point-free column law in Theorem 2.3 is the next distinct stress test: its absence of short averaging configurations is not full difference uniqueness. No replay of its prime/sphere construction claimed here.
- Keep true holes and repeated-pair costs separate on every relaxed sample. The exact missing moment identity may help with a q-resolved bound but is not a substitute for uniform D-gap + inverse completeness.

## Replay

Run python3 research/fang-ownership-stress/replay.py. This checks the exact finite law at m=2 and the caps by exact rational arithmetic for m=2,3,4,8,16; both explicit m=3 witnesses; true-vs-signed weighted slack. Random draws are not needed for the regression. No inference from finite enumeration to an asymptotic Sidon bound.


## 6. Lean closure of the finite interfaces; spaced-moment refinement

The earlier standalone FangOwnership.lean module at 3fea433715c79542ddab9073cfe90195bd1be2e6 passed the pinned Lean kernel and all eighteen named axiom checks in GitHub Actions run 48703108214 (https://github.com/Svyable/unsolved-math-lab/actions/runs/48703108214). This certifies the finite witness, block-law enumeration and weighted algebra, not the asymptotic arguments in sections 3–4.

New module FangMomentLadder.lean imports that exact finite multiplicity definition. It strengthens the cutoff bound of PR #68 (COVER-ZERO-ALL-MODULUS-GATE.md, f6176bbe76fb07be7f52cfa14a4c9f216e18087d). Let h_1<...<h_m be positive indices of genuinely missing multiples q*h_i, with q>0. Let R_B count actual global missing positive distances <= B. At most R_B of the indices can have q*h_i <= B. All remaining actual distances start at B+1 or above and are separated by at least q. Thus, putting s=max(0,m-R_B),

    q^2 sum_i h_i^2 >= L(q,B+1,s) := sum_{j=0}^{s-1} (B+1+q*j)^2.

This bound is valid for arbitrary mark lists, not just Sidon sets. The numerator of Fang's normalized moment is q^3 sum_i h_i^2, hence is at least q times L. The rounded first multiple could sharpen the base further; B+1 suffices here. The full ladder dominates the former constant-cost lower bound s*(B+1)^2, strictly when q>0 and s>=2.

Inverse: if q^2 sum_i h_i^2 < L(q,B+1,max(0,m-r)), then R_B>=r+1. For any nonnegative integer weights W on 1..H with B<=H and W(d)>=c throughout 1..B, the genuine globally missing sum is at least (r+1)*c. In particular the unnormalized triangular missing sum is at least (r+1)*(H-B). Dividing by H^2 yields the boxcar autocorrelation defect. This is an exact, all-modulus, finite implication with no strict/global substitution or endpoint profile assumptions.

Proof obligations and boundaries: sixteen new Lean axiom reports, integrated with the eighteen existing reports in pinned v4.35.0-rc2 CI. The new module is a proof candidate until its exact head passes; no local Lean toolchain. The independent Python replay (moment_ladder_replay.py) actually ran: 70,400 bounds, 32,330 strict improvements over constant charging, 45,904 inverse weighted-gap instances, all assertions passed. The replay exhausts all subsets of [1,8], q=1..5, first 1..5 missing multiples and B=0..10, not an asymptotic proof.

Remaining gate: force a small moment in the genuine saturation profile class. For fixed q, m=Theta(N^(1/2)), B=Theta(N^(3/4)), the relative spacing gain over the old cutoff bound is only O(q*m/B)=O(N^(-1/4)); the strengthened finite ladder by itself does not change the leading asymptotic coefficient. Growing moduli could matter, but existence of a sufficiently small moment at such a modulus is unproved. This does not supply a uniform D-gap, nor certify inverse completeness, nor establish a positive epsilon improvement to 2sqrt(2)/3. Do not promote it as any of these.
