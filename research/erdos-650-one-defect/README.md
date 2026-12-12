# Erdős 650: one-defect trajectory matching

Status: WRITTEN, independently derived here; external novelty and formal proof of the apex not certified. Not a solution of the unrestricted 3N case. No third-party code copied. Prior work: van Doorn–Li–Tang, arXiv:2603.28636; own PRs #99, #102, #103, #109, #111. This branch is isolated from those PRs.

## Exact theorem
Let integers k>=3, N>=1, real x>=1, and finite A subset of {1,...,N}, with |A|<=k^2+k-1. If at most one d in A has a number of multiples in (x,x+kN) different from k, then there is an injective function b:A -> positive integers in this open interval with d dividing b(d).

## Proof
For a nonempty subset S of A let s=|S| and partition the open interval into k disjoint width-N strips, assigning internal cut points to the strip on their left; the two outer endpoints are omitted. Let g_i count the multiples of any d in S in strip i. A regular d has exactly k multiples in the interval. Every strip has at least one such multiple: the only possible exception is the last strip when d=N and x is divisible by N, in which case d has exactly k-1 multiples and is not regular. Thus a regular d has exactly one multiple in each strip; its positions are consecutive terms of its arithmetic progression. For any i<j its two marks determine d via their difference divided by j-i. There are at least s-1 such divisors, so g_i*g_j>=s-1 for every pair.

At the first interior cut x+N, the last multiple at or before the cut and the next multiple after it are within strips 1 and 2 (k>=3); their difference is d. Hence g_1*g_2>=s without any regularity assumption.

Suppose Hall fails, so sum_i g_i<=s-1. If s=1 this is impossible since the interval contains a multiple. For 2<=s<=k^2, all pair products >=s-1, so multiplying them and taking the geometric mean, followed by AM-GM, gives sum_i g_i>=k*sqrt(s-1)>s-1. For s=k^2+1 equality forces every g_i=k, contradicting g_1*g_2>=s. For k^2+2<=s<=k^2+k-1 all pair products exceed k^2. If min g_i=k, all other g_i>=k+1; if min g_i<=k-1, all other g_i>=k+2 and min g_i>=1; if min g_i>=k+1 the bound is stronger. In every case sum_i g_i>=k^2+k-1>=s. Contradiction. Hall gives the matching.

The same argument supplies a finite obstruction: any failing Hall subset of size <=k^2+k-1 contains at least two irregular divisors.

## Falsifier of an overstrong bridge
N=6, x=1, k=3, d=2 and d=3: the last multiples in the three strips are (6,12,18) for both, so arbitrary last-multiple trajectories do NOT determine stride. The missing property is one mark per strip; these divisors are irregular. Boundary: x=N=6, k=3, d=6 has exactly two multiples, 12 and 18. Never silently close the outer endpoints.

## Evidence labels
TrackPair.lean: proposed finite algebraic core; compilation and axiom report required before certified label. check.py: finite profile and interval checks, not a proof. Full interval arithmetic/Hall transport remains written and must be formalized. No registry submission. No exact optimality claim. Next flip: derive a per-subset defect budget from internal consecutive pairs that forces Hall without the one-defect restriction, or exhibit a genuine Hall failure.
