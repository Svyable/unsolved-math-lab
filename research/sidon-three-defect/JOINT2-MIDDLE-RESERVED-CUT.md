# Joint 2: localized demand excess with middle budget inside the cut

2026-12-11 · Agent-assisted written finite theorem and exhaustive small-model replay; **not Lean-certified**, no novelty claim, no uniform Sidon D-gap or improved bound. Joint 1 is an input specification, not imported proof status. This is a candidate adapter for Joint 2, not Joint 2 solved.

## Exact interface

Let D be a finite set of distinct positive integer distances. Partition the actual positive-difference owners into finitely many types T (including middle short-distance owners; use a residual type if needed). A type t has allowed support S_t ⊆ D: every actual owner of that type whose distance is in D lies in S_t. These supports may be overapproximations, but must be proved from geometry, not inferred from a label pairing. A genuine Sidon set has at most one owner per distance. Write O_t ⊆ S_t for occupied bins of each type; these sets are pairwise disjoint. All owners in D must be represented in the partition for a hole statement. Put q_t ≤ |O_t| for proved lower quotas. The budgets refer to distinct distances, not numbers of marks or pairs counted with multiplicity before the Sidon cap.

## Lemma A: all-type Hall demand cut (written proof)

For every subset J ⊆ T,
    sum_(t in J) q_t ≤ |union_(t in J) S_t|.
Proof: disjointness gives sum |O_t| = |union O_t|, and this union is contained in union S_t. Hence a single strict reversed inequality refutes the joint profile under the cap. Middle belongs to T and to the subset search, not a post-hoc correction.

Conversely, for the abstract finite support/quota problem (NOT the geometric Sidon realization problem), all subset inequalities suffice: create q_t labelled demand slots with neighbors S_t. Every subset of slots has at most sum q_t for its represented types, while its neighborhood is the union of the corresponding supports. Hall's marriage theorem supplies distinct bins for all slots. This is a characterization only of the relaxed ledger, not of realizable positive-difference configurations. No transfer of inverse completeness follows.

Example: D={1,2,3,4}, L and R each have support {1,2}, middle M has support {2}, with q_L=q_R=q_M=1. Every proper subset of the three types passes, total demand is 3 ≤ 4, but the full subset has only two available bins. This demonstrates why the middle demand must enter the same cut. It is an abstract ledger example, not a Sidon counterexample.

## Lemma B: upper cut forces actual missing bins (written proof)

For any W ⊆ D, subset J ⊆ T, and proved upper bounds b_t(W) ≥ |O_t ∩ W| for types outside J,
    holes(W) ≥ max(0, |W| - |W ∩ union_(t in J) S_t| - sum_(t notin J) b_t(W)).
Indeed, the occupied bins from types in J lie inside W intersect their union of supports, and the remaining occupied bins number at most the sum of upper bounds. Subtract from |W|; holes are globally missing because the owner partition is exhaustive and the cap is true.

Middle budget can be charged within this theorem: if |O_M| ≤ B_M and |O_M ∩ (D\W)| ≥ a_M, then |O_M ∩ W| ≤ B_M-a_M. The assumptions imply B_M ≥ a_M. These must be derived for the same ledger and same window; no independence assumption or double counting. In particular, a lower demand on the middle outside W consumes capacity that otherwise might cover W. Lower quotas alone do not prove missing bins.

Example: D={1,2,3,4,5}, W={1,2,3,4}, L,R supports {1,2}; M has total upper budget 2 and lower outside-W demand 1. With J={L,R}, the bound is 4-2-(2-1)=1 genuine hole in W. Realizability is not claimed.

## Weighted bridge

If W ⊆ {1,...,L}, L<H, then each globally missing bin in W pays at least H-L to the unnormalized triangular missing cost at cutoff H. Thus Lemma B's positive deficit k forces cost ≥ (H-L)k. If L≤βH with β<1 and k≥δH with δ>0 uniformly over the intended profile class, this yields cost ≥ (1-β)δH². The adapter to the actual normalized defect, cutoff rounding, and joint profile constants still need proof. A positive missing cost is not automatically a contradiction to an unspecified vanishing-defect normalization.

Existing upstream interface: [EndpointOwnership.lean](EndpointOwnership.lean), blob 7b51fe8b44427c8bcc30e375a008965271ae6a3a, contains weighted_hole_balance, cap_impossible_of_cross_budget, short_holes_pay. The present note refines the aggregate capacity interface into subset cuts and includes the middle-window budget. It does not claim those existing declarations certify these new statements.

## Exhaustive finite replay (Python 3, no dependencies)

Enumerates every support triple on three bins, checks Hall equivalence for every exact quota triple, then checks the signed RHS of Lemma B for every realizable assignment, every W and J, with exact outside-window charges. The nonnegative version follows since holes ≥ 0. Executed in the agent's local Python runtime; 544768 assertions counted, no failures. Same-agent verification, not independent review. This is finite regression evidence; the written proof above is separate.

~~~python
from itertools import product
B=3; K=3
checks=0
for supports in product(range(1<<B), repeat=K):
    feasible=set()
    assignments=[]
    for a in product(range(-1,K), repeat=B):
        if any(t>=0 and not (supports[t]>>d&1) for d,t in enumerate(a)): continue
        counts=tuple(a.count(t) for t in range(K))
        feasible.add(counts); assignments.append((a,counts))
    for q in product(range(B+1),repeat=K):
        hall=True
        for mask in range(1<<K):
            union=0; demand=0
            for t in range(K):
                if mask>>t&1: union |= supports[t]; demand+=q[t]
            if demand>union.bit_count(): hall=False; break
        assert hall == (q in feasible)
        checks+=1
    for a,counts in assignments:
        for W in range(1<<B):
            holes=sum(a[d]<0 for d in range(B) if W>>d&1)
            for mask in range(1<<K):
                U=0; remainder=0
                for t in range(K):
                    if mask>>t&1: U|=supports[t]
                    else: remainder+=counts[t]-sum(a[d]==t for d in range(B) if not (W>>d&1))
                assert holes>= W.bit_count()-(W&U).bit_count()-remainder
                checks+=1
print(checks)
~~~

## Promotion gates / next obligation

1. Pin actual Joint 1 profile hypotheses and normalize defect on a common scale; the full two-joint spec was not located on main in this intake. Do not silently substitute this relaxation for the full spec.
2. Prove exhaustive typed owner partition and geometry-derived supports, including middle short distances; prove quantitative quotas/upper budgets without assuming the desired gap. Distinguish label-paired cubic obstruction from all endpoint-profile arguments.
3. **Next invest:** derive either a uniform Hall demand excess for a joint subset of types (infeasible profile), or a uniform positive deficit in Lemma B on a genuinely short window. Explicitly show the quantified bound survives cutoff rounding and gives the required normalized D-gap; if the relaxed cuts all pass, use that as a diagnostic, not an inverse completeness theorem.
4. Port finite cuts into Lean with finite sets and exact cardinalities, audit axioms, require exact-head CI. Lean/lake unavailable in this runtime; no certification claimed.
5. Inverse completeness and the fixed epsilon below the symmetric ceiling remain separate open gates. No Postprint, eponym, registry claim, or solved status.
