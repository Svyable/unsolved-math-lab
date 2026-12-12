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
