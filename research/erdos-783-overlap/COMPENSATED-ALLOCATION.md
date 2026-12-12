# Constructed compensated collision allocation

Parent #155 at 97d14cc7b62a4bf572a5991a4bdcc65ab7915b1a; actual CreditRepair/CreditAllocation source blobs 36045d68f244eadb3a3b6a5698033c66d01a7998 and da776303c15cc88f35a7e5aa6f055ee96fb9082d. Parent verification is not inherited; all imports are rebuilt.

## Written proof of full sharp finite target

Let T=small N A. At actual mark m, let D be active divisors, S=D∩T. For each active unordered pair U assign HALF-INTEGER credit (2-|S\U|)_+/2. There is at most one large divisor at any positive mark m<=N: two would be coprime with product>N, contradicting common divisibility. Thus |S|>=|D|-1. Local capacity: for r=|D|<=2, at most one pair has credit<=1. For r=3 at least two small divisors, so at most one pair gets credit 1 and the other two get <=1/2. For r=4 each gets <=1/2, six pairs spend <=3. For r>=5 every pair misses at least two small divisors so all credits zero. In all cases total <=r-1 (or zero for r=0). This is an explicit nonnegative allocation, not a signed triple-count identity or a max-flow existence assumption.

For a conflicting pair U with product d<=N, q=floor(N/d)>0, C=T\U. At its occurrences there are exactly q hits, and the sum of other-small cardinalities is sum_{c in C} floor(q/c) by coprime product divisibility and composed floors. Twice its allocated credit is at least 2q-sum floor(q/c). If harmonic(C)<1, integer floor slack makes sum floor(q/c)<=q-1. Thus twice credit >= q+1 >= (N+1)/d. This is the parent's pairDemand condition. Every non-conflict pair has zero demand. Therefore the allocation constructed in CompensatedAllocation.lean satisfies all four Allocation fields, and the parent repair_of_allocation yields coefficient FOUR. The small-budget condition harmonic(T)<=1 implies every conflicting pair has strict remainder budget: at least one endpoint in T contributes strictly positive mass and is removed.

The stronger variant needs only the strict remainder condition at each conflict pair, not global harmonic(T)<=1. Example A={2,3,5}, N=30, harmonic(T)=31/30 and actual triple at 30; every remainder has mass<1. This is not the asymptotic original Erdős 783 problem or a historical priority claim.

## Hypotheses and controls
- Coprimality required for active large count and arithmetic product count; positivity for removed weight/floor bounds.
- No overlap multiplicity cap, no local-uniform-credit hypothesis, no asserted flow existence, no analytic input.
- N may be zero in the finite statement (empty occurrence set and no positive conflict).
- Capacity falsifier A={2,8,16},N=16 at m=16 has two large active divisors and spends 5 half-units against cap4; coprimality fails.
- Strict remainder cannot be weakened mechanically: at A={1,2,3},N=8, pair {2,3} has C={1}, sole hit 6 gets half-credit 1, demand in half-units is 9/6>1.
- Kernel candidate controls: two_large_falsifier, triple_boundary.
- Independent JS replay {"families":6963,"smallBudget":4635,"remainderBudget":5325,"beyond":690,"triples":85,"marks":216426,"pairDemands":10918,"capacityChecks":216426,"example":{"budget":false,"remainder":true,"triple":true,"loads":[["2,3",9],["2,5",5],["3,5",3]],"excess":9}}. All checks use integers/BigInt, no floating-point estimates.

Status: written proof + committed Lean candidate + independent computational replay. No local Lean compiler; dedicated exact-head gate required. No upstream, Palomar or merge.

## Discrete strengthening (follow-up)
The exact sufficient condition is FloorBudget: for each conflicting pair U, q=floor(N/prod(U)), sum_{c in T\\U} floor(q/c)<q. It implies the same explicit allocation with no harmonic estimate. Strict harmonic remainder implies FloorBudget, but the converse fails: A={2,3,5,7,11}, N=121, all ten conflict pairs pass the floor gate, yet the remainder after {7,11} has mass 31/30. This is a genuine finite strengthening, not a different objective. New named declarations: halfFlow_corrected_lower, halfFlow_demand_of_floor, floorBudget_of_remainder, compensatedAllocationOfFloor, sharp_repair_of_floorBudget. The first parent proof is refactored through an exact integer demand inequality, avoiding simultaneous rewrite ambiguity. Sixteen named reports required at the new head.
