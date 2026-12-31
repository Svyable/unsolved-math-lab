# Exact cut / budget / excess bridge (2026-12-12)

**Written theorem; candidate Lean source pending exact-head CI.** Classical
Hall-with-deficiency consequence; no novelty or conjecture resolution claim.
Independent exact Python replay: 5,058 finite unit graphs in both ordinary and
optimized mode, plus positive/proper-cut, empty, and indivisible controls.

## Statement

For a finite row set I, each row i has eligible distinct real slots t(i)
in {0,...,N-1}. Let D = max_{S subset I} (|S| - |union_{i in S} t(i)|)_+.
There is an injective assignment of every row to an eligible real slot or
one of k distinct dummy slots iff D <= k. In particular D is the exact
minimum unpaid-unit count, attained. Dummy slots are outside the real
range; nonempty row subsets see all dummy slots. Apply Hall to the enlarged
neighborhood; conversely any assignment injects a subset into its real
neighborhood plus those k slots.

This is a new interface to the existing owner-location spine, not a change
to its definitions. For site tariffs with integer capacities, instantiate
real slots as disjoint owner-specific slots. Every subset of rows confined
to a set of sites can be charged at most their total capacity before paying
excess. Weighted rows may be split into units for a LOWER bound, not an
equivalence for indivisible assignment. Three rows of weight 2, two owners
with budget 3, all eligible: split deficit 0, true indivisible minimum 1.
The proper-cut example has three rows, slots {0,1,2}, neighborhoods
{0},{0},{1,2}: whole-set deficit 0, maximum subset deficit 1.

## Exact hypothesis ledger (clone plan, not status)

| Front and pinned input | Crossed | Owed / exact wall |
|---|---|---|
| #460 Svyable/erdos-460 #106 f4cee04e752aab98f04ff7adf2ae773e7f41b547; #122 5b675c136e17baf956dd2b83e941c60b3bca85b7; #120 ea55ec3f6c248bf660b7f89e43fd8e699151e7c2; written #95 01562f192be3827fefe0bb5c4ba46e06945653c9 | Unitized cuts bound forced charge from below with a fixed endpoint, strict positive offsets, fixed convention and verified real owner eligibility. | Same-sequence divergence lowerWeight(n,A,L)+deepWeight(n,L,F,D) with #95 parameters L=ceil(exp(2W)), W=(log n)^(2/3)(log log n)^(2/3), F=floor(log n), D=floor(sqrt(n-1)), or explicit jointly bounded subsequence. Written upper error not kernel-checked here. Old small-excess claim falsified by delay (#79); no revival. Must derive exact weighted geometric cuts or indivisible assignment structure from actual greedy order. |
| Sidon Svyable/erdos-30 #36 70f0d3a4523935129dd809a449c29a8b33e495c5; #40 2436ad88cd3b1ff22c8341b68e19c64804b734df | Unit capacity of distinct unspent lags; anchored incidence can give cut bounds if its slot eligibility and demand are established. | Joint1 near-ceiling profile -> uniform positive anchored demand deficit in a realizable middle (Joint2); multiplicity of one lag not independent slots. No epsilon or coefficient. |
| Collatz Svyable/collatz main ab4f6c498b6f73e9fc60e3815f1d519c49117d58; #67 d74f017ca4541c2308f9ece6bd5b92b0b246a525; #68 10fb40957a09bb207947a7510c3210b7c5d7e79b | Only a proof-plan analogy: a cut is an obstruction certificate. PaidConnectivity.Reach already characterizes invariance under orbit steps and admitted strictly lower-rank comparisons. | For every actual remaining B, exhibit Reach collatzStep (Paid admitted rank B) B (9*B-1), or an invariant cut separating them. Matching is not graph reachability; no license imported. |
| #650 Svyable/erdos-650 #6 c3e1f752948524ed6524a8307f64b01cedb9a0c5; #7 52e4314e62f3b94e286e511cd44bd0cea818cf1f | Exact open-real-interval wrapper Erdos650.f3_nine : f3 9 = 9, and independent Erdos650Three.f3_nine in #7, using Hall with k=0. Existing proof sources are distinct from main's length-2N problem. | Preserve convention, check exact-head workflow and axioms in the actual proof branch. No duplicate theorem or upstream action. |
| Charge spine Svyable/unsolved-math-lab main 08e1023caf56e657e2186db0e979c67dd6842f20; #93 ee6b61ee29dfa662bb94a6e746a62b64cbad9024; #94 419c6853251154fbe0bc12084bab4f33c6bd68d8 | After-assignment excess inequality in OwnerLocationCharge.lean; pre-assignment exact maximum cut deficit for unit-slot relaxation here. | Establish row eligibility and capacities at actual endpoints and a weighted/indivisible adapter; otherwise only lower bound. |

## Next flip

Do not optimize a relaxed assignment and call that a greedy, Sidon, or
Collatz witness. Construct a cut whose demand/capacity gap follows from
the actual geometry; determine whether the unitized cut already gives a
uniform obstruction or the indivisibility gap must be quantified.

## Replay

Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474,
Lean 4.33.1 (same pin used by #460 owner-wheel CI). The workflow checks the
actual PR head, warnings as errors, no admitted axioms, all named axiom
receipts, and two independent Python modes. Local Lean was unavailable
when authoring; no Lean status until kernel/CI evidence exists.
