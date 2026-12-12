# Erdős 845: critical smooth-sum count

WRITTEN unconditional proof; novelty provisional; no kernel verification claimed. AI-assisted. No upstream or registry submission.

For odd p>=3 let R_p(X) count positive integers <=X expressible as sums of distinct 2^a p^b (a,b>=0) with maximum <p times minimum. Then R_p(X) >>_p X/sqrt(log X).

Finite version: for T>=1, k=ceil(log2(pT)), K=k+1, q=ceil(sqrt(K)), one has 32q R_p(2pTK)>=Tk.

Proof. B_t={2^a p^b in [t,pt)} has exactly one element for each a<log2(pt), thus k_t=ceil(log2(pt)) distinct 2-adic valuations. Two subsets differ modulo 2^k_t at their least differing valuation. The uniform subset sum has mean mu_t=sum(B_t)/2 and variance sum(b^2)/4. For T<=t<=2T its variance is <=p^2 T^2 K. Since B_(2T) is 2B_T plus one odd p-power, mu_(2T)-mu_T>=Tk/2. Means are monotone: at most one element t expires and is replaced by pt when t increases to t+1, and at most one new power-of-two exponent enters. Each mean increment is <=2pT. Set H=2pTq and greedily choose centers at least 3H apart, starting at mu_T. For r chosen centers the total mean range is <=r(3H+2pT)<=4rH, so r>=k/(16pq). Each disjoint band of radius H contains at least 3/4 of its distinct subset sums by Chebyshev; removing zero leaves at least 2^k/2 positive sums since k>=2. All lie <=2pTK. Hence R_p(2pTK)>=r 2^k/2>=Tk/(32q). Choose T comparable to X/log X with a sufficiently small p-dependent constant.

Prior art: van Doorn–Everts https://arxiv.org/html/2511.04585v1 (density zero for ratio below p; universal ratio 6 for p=3), https://www.erdosproblems.com/845 and its discussion. No exact critical lower bound located in initial indexed search; priority is not established. No external code copied. Repo license not located: resolve before external code reuse.

Local exact Python checks, both normal and -O: 2500 windows, 500 full residue bijections, 55 separated-band replays. Closed-window residue collision (1,3 modulo 4) and even-p duplicate [2,2] at p=t=2. These are finite controls only.

## Formal progress

The first-principles implementation now uses Lean 4.33.1 core alone, without Mathlib. Window.lean constructs the actual dyadic columns and proves their unique half-open-window correspondence, injectivity, exact doubling, actual center travel, and actual unit-step bound. Packing.lean certifies a deterministic separated sublist and its count budget. Both modules passed local warning-as-error replay with standard axioms. Concentration.lean develops exact finite second-moment and concentration identities. Critical.lean supplies the binary-residue injection.

The complete finite lower bound and asymptotic transfer remain WRITTEN: the new components must still be joined to an actual list of distinct represented integers. No priority, main-conjecture resolution, or full-density certification is claimed.

Run bash replay.sh from this directory. Dedicated CI checks out the exact source commit, compiles with warnings as errors, checks a complete named axiom inventory, and runs the independent checker in normal and optimized modes. Exact-head CI status must be read at the current commit; workflow existence is not a passing result.

The local execution environment disconnected during integration. Component checks with returned exit0 are recorded above; pending checks are left to exact-head replay.
