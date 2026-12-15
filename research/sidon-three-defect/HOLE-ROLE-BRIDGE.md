# Joint 2: the anchored hole/sum bridge

Base: 42c5fe73b590d93f54ddfb11cd59d55b7cace1f0 (draft #107).
Use the actual integer Sidon definition including repeated summands, and an actual insertion point x not in A. No near-extremal, Singer-proximity, random or arbitrary-lag model is imported.

For a point a in A let Delta=A-A (signed, including 0) and Sigma=A+A.

**Exact identities.**

* a is a child (summand) in some valid ordinary conflict x+p=b+c iff x-a belongs to Delta.
* a is a parent in some ordinary conflict iff x+a belongs to Sigma.
* a occurs in both roles iff both occupancies hold; the two conflicts are necessarily distinct.
* The entire ordinary conflict collection is role-separated iff there is no a in A with both occupancies.

These existence equivalences hold before imposing Sidon uniqueness. The Sidon assumption is used for the cost bridge: define
    H_A(x) = {a in A : x-a not in Delta and x+a in Sigma}.
Every anchor in H_A(x) is a genuine conflict parent that cannot be any conflict's child. Distinct protected parents therefore supply pairwise disjoint ordinary conflicts, even if their children are parents of other unchosen conflicts. Every actual repair D, with (A minus D) union {x} Sidon, obeys |H_A(x)| <= |D|. The Lean theorem takes any duplicate-free list of protected anchors and constructs the conflict list with exactly those parents. No assumed matching, role separation, or profile distribution enters.

**Hole adapter.** For d not in Delta and a in A, x=a+d is outside A. The original anchor a cannot be a child in any conflict at x and is a protected parent exactly if 2a+d belongs to Sigma. Thus the target is a joint occupied-sum/missing-difference statistic at actual holes, not a global average of insertion costs.

**Falsifier.** A={0,1,4,10,12,17}, B={0,1,8,11,13,17} are genuine Sidon sets with exactly the same signed difference set (and hence the same difference multiplicities). At the same anchor a=17 and same hole x=2, d=-15 is absent in both, but 19 is a sum in B (8+11) and not A. Lean checks Sidon, universal signed difference equality and the protected-anchor distinction. The complete counts H_A(2)=empty, H_B(2)={17} are independently replayed, and x=3 reverses the counts. Missing d alone also does not force any parent (A={0,1,4}, a=0, d=7). The reflection-only control A={0,2}, x=1 shows that absence of ordinary conflicts does not make insertion legal.

**Hypothesis ledger.** Integer equations, exact difference membership, exact sum membership, genuine Sidon uniqueness, and the actual repair definition cross from #107. The original forced profiles, any independent cheap-hole or swap upper bound, the conversion to a normalized D-gap, and the uniform asymptotic quantifiers do not cross. PR #105's localized insertion rigidity cannot by itself give a D-gap; the missing cheap-repair/profile interaction remains. The next useful lemma must control this anchored joint statistic at the forced windows, and independently force a budget for actual repairs/augmentations, or directly derive an inequality on D. No implication from expensive repair alone to a uniform D-gap is claimed.

Comparison: #105 supplies incidence and localized rigidity, #107 supplies the role-cut cost, #147 formalizes the exact matching optimum for Above and joint insertion. The present bridge is for arbitrary x (including internal holes), identifies the exact occupancy tests and constructs the protected collection from them. Literature novelty is not established; the parent/child equivalences are elementary identities.

## Reproduce

    bash research/sidon-three-defect/check_hole_role.sh

The script copies the unchanged parent RoleCut.lean and new module to an isolated directory and compiles with Lean 4.36.0, warningAsError. All exported theorems in both files are audited. Python and Python -O both enumerate genuine finite integer Sidon sets and actual repairs. No broad search was used to infer any universal theorem.

## Direct bridge to the positive D-budget (follow-up)

Use the same original set, not its repaired version. Folding signed protected-anchor lags to their absolute values can identify distinct anchors only if they form a reflected pair about x. Sidon uniqueness allows at most one such unordered pair. Hence at a fixed x, the weighted protected-anchor mass in a window is at most the positive missing-difference mass of that window plus one largest weight. Without a reflected pair, no correction is needed. A={0,1,8,10,13}, x=7 has protected anchors 1 and 13 and missing lag 6: the correction is sharp on genuine arithmetic.

The single-x bound by itself is unlikely to pay the normalized D-gap: a window of length H has at most O(sqrt(H)) Sidon points, and the usual kernel scale is O(1/H). At H~N^(3/4) this gives only O(N^(-3/8)), below N^(-1/4). The important new bridge is global.

**Translated-family theorem.** Fix any missing signed lag t (so A+t is disjoint from A). For each b in A insert x=b+t. Consider actual off-diagonal protected pairs (b,a), with b≠a, a in A, b+t-a missing and b+t+a an occupied sum. At every fixed t the signed map (b,a) ↦ b+t-a is injective: equal lags imply equal nonzero ordered differences b-a, which are unique by Sidon. Thus any positive missing lag is billed at most twice, once for each sign, even across all insertion points. With arbitrary nonnegative weights w and any window of positive lags, write D_w for the sum of w over the actual missing lags in that window. Then

    sum_{b in A} sum_{a in H_A(b+t), a != b, |b+t-a| in window}
        w(|b+t-a|) <= 2 D_w.

The one-sign version has constant 1. No per-x correction or assumption on cross-hole overlap is required. Lean uses an arbitrary duplicate-free list of actual off-diagonal rows, arbitrary Nat weights (exact common-denominator rational masses), and an explicit complete list of missing positive lags in the window. The real-valued statement follows from the same finite injection argument; asymptotic normalization and kernel approximation are not imported.

Both restrictions matter. At A={0,1,5,8}, t=6, the diagonal rows b=a=0,1,5 each have protected status and all charge the same lag 6, so adding the diagonal falsifies the factor-two budget. At the same A and t=2, the off-diagonal rows (b,a)=(0,8),(5,1) have signed lags -6,6, both missing and both protected. The unsigned factor two is sharp in the window {6}. All three sharpness examples are kernel-checked.

**New exact flip target.** For the actual forced near-extremal profiles, find a single missing shift t=t(A) and sufficient off-diagonal protected mass
    sum w(|b+t-a|) >= c N^(-1/4)
under the actual D-kernel weights, on the same A and window. This directly forces D >= (c/2) N^(-1/4) without a cheap repair/swap premise. To beat the registered coefficient, c/2 must exceed the relevant remaining defect threshold, after the other proved contributions are counted. The supply, not the global accounting or repair upper bound, is now the open part of this particular route. A missing shift need not have protected rows; a single translated family may still carry insufficient mass. No uniform lower bound or coefficient improvement is claimed.

The new module PositiveHoleBudget.lean is replayed by the same check_hole_role.sh. Independent Fraction tests verify the two weighted inequalities and all sharpness controls; they are not evidence for the asymptotic supply.
