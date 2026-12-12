# Erdős 650: weighted multicut extension

Status: WRITTEN unconditional proof; priority not established; Lean core below is an unbuilt candidate. No resolution of the general scaled matching problem is asserted. AI-assisted. Base 08e1023caf56e657e2186db0e979c67dd6842f20. Related local work: #99 (t=3,m=9), #102 (t=3,m=10), #103 (computational relaxation through 13), #111 (single-cut injection). Prior mathematics: van Doorn–Li–Tang, arXiv:2603.28636 (t=2). No external proof code copied.

## Statement
For integers t>=3, m>=0, every set A of m positive integers at most N, and real x>=1, let f_t(m) be the largest number universally matchable to distinct multiples in (x,x+tN). Then f_t(m)=m when m<=4 floor(t^2/4)+1. For t=2k, k>=2, f_t(m)=m also when m<=4k^2+k.

## Proof
Take a nonempty subset S of A, s=|S|, and partition its neighborhood into t blocks, left-open and right-closed except the last block, which is open on the right. Let x_i be the counts. At the cut c=x+iN, a divisor a gives the pair (a floor(c/a), a(floor(c/a)+1)). The first member is strictly greater than c-a>=c-N, the second at most c+a<=c+N, and the pair determines a by its difference. All cuts satisfy x_i x_{i+1}>=s except possibly the last, where only a=N can be lost and x_{t-1}x_t>=s-1. If s=1, there is a multiple in the interval.

For s>=2 let X be the sum of odd block counts, Y the sum of even block counts, K=floor(t^2/4). Put edge weights 1 on odd edges, 0 on even edges for t=2k. For t=2k+1 put w_{2j-1}=k-j+1,w_{2j}=j for j=1..k. In each case the weighted incident degree is constant separately on odd and even vertices. If W=sum w, the odd marginal is W/ceil(t/2) and even marginal W/floor(t/2). By Cauchy-Schwarz,
 (sum w_i sqrt(x_i x_{i+1}))^2 <= (W/ceil(t/2))*X*(W/floor(t/2))*Y.
The left side is strictly greater than W^2(s-1) (a positively weighted nonfinal edge exists), so XY>K(s-1). Thus g=|Gamma(S)|=X+Y has g^2>4K(s-1). A Hall failure g<=s-1 requires s>4K+1. Hall proves the first claim.

For even t=2k, disjoint pairs also give g >= (k-1) ceil(2 sqrt(s))+ceil(2 sqrt(s-1)). If 4k^2+2<=s<=4k^2+k, both ceilings are >=4k+1, giving g>=4k^2+k>=s. Together with the first claim, Hall proves the second claim. In particular f_4(18)=18, f_5(25)=25, f_6(39)=39.

## Exact wall / falsifier
The final cut genuinely loses one stride: N=x=5, t=3, A={5}; multiples are 10 and 15, not 20. Do not replace the last bound by s. Occupancy alone does not rule out four-block profile (4,5,4,5) at s=19: all adjacent products are 20, total 18. This is NOT a realizable interval counterexample; test arithmetic progression closure next.

## Evidence and certification
Independent exact Python replay (check.py) ran locally in normal and optimized mode: each PASS 488250 occupancy profiles; 46952 actual interval/subset cases; endpoint and f4(18) rounding. These finite tests do not replace the written proof.
Lean core candidate: pair_sum_ge and eighteen_cut, using mathlib pin from #111 (Lean v4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474). No local Lean executable; build, axiom audit and exact-head CI are pending. The real-interval and general path/Hall transport are not yet Lean-formalized here. Priority: internal searches found the three-block claims, not this general scale statement; external scan not exhaustive. No Palomar submission or merge.
