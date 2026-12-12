# Erdős #650, length 3N: ten matches by saturated-column doubling

**Kernel-checked unconditional finite variant:** `Erdos650.fScale_three_ten : fScale 3 10 = 10`. The full Hall/divisibility transport passed [the exact-head proof run](https://github.com/Svyable/unsolved-math-lab/actions/runs/48980256561) at proof commit `2f2b1223cbd50624d2420d905dd4817d50c2ff05`. Both named transport audits use only `propext`, `Classical.choice`, and `Quot.sound`. No claim of historical novelty, no Palomar intake, no change to FC research status. AI-assisted. The exact variant is not the original solved 2N problem.

## Statement pin and scan
Use the definition Good / f3 in [formal-conjectures PR #39](https://github.com/Svyable/formal-conjectures/pull/39), head 493c3e827a32acf1d48e3c0b4da81e5c98a88cff, research/erdos-triple/Triple.lean, and the corresponding fScale 3 definition in [lab PR #99](https://github.com/Svyable/unsolved-math-lab/pull/99). Our target: for every natural N, every A subset of {1,...,N} of cardinal m<=10, every real x>=1, there is an injective choice of distinct multiples b(a) in the **open** interval (x,x+3N), a|b(a). Consequently f3(m)=m for all m<=10, in particular f3(10)=10. The upper bound is simply the size of A.

Literature: van Doorn, Li, Tang, *Optimal bounds for an Erdős problem on matching integers to distinct multiples*, arXiv:2603.28636v1 (https://arxiv.org/abs/2603.28636), original 2N formula and 3N direction; https://www.erdosproblems.com/forum/thread/650?order=oldest discusses the 3N distinction. Public exact f3(10) and Palomar search found no matching entry, but registry and literature completeness are not established. Previous #39 and #99 stop at 9. No claim of priority.

## Proof (all real x>=1)
For a subset S of A, let G be the union of its positive multiples in I=(x,x+3N). Split G into L=(x,x+N], M=(x+N,x+2N], R=(x+2N,x+3N); denote sizes l,m,r and s=|S|. Suppose Hall fails, so l+m+r<s<=10.

For each a in S, use the consecutive multiples u<=x+N<u+a straddling the first cut, where u=a floor((x+N)/a). Since 1<=a<=N, u>x and u+a<=x+2N. The map a -> (u,u+a) into L×M is injective because difference recovers a. Thus s<=lm. At the second cut the same construction maps every a<N into M×R (the last endpoint is strict); the sole possible omission is a=N. Hence s<=mr+1. Checking m=0,...,9 (or elementary integer inequalities) gives the unique Hall-deficient profile s=10,l=r=2,m=5. This finite check is in the Lean core and Python checker. In particular the first-cut injection is onto L×M.

Write L={u<v}, M={t1<t2<t3<t4<t5}, R={p<q}. Every pair (w,t) in L×M therefore has difference a=t-w in S, with a|w and a|t, and a<=N. Its next multiple 2t-w=t+a is strictly above t and at most x+3N. It cannot equal x+3N: equality forces t=x+2N and a=N, hence w=x+N. Necessarily t=t5 and w=v (because u<v<=x+N). But the saturated pair (u,t5) would then have difference t5-u>N, impossible. Thus all these next multiples belong to G.

For t5 the two distinct successors 2t5-v<2t5-u are above t5, so they exhaust R and p=2t5-v, q=2t5-u. For i<5, z_i=2t_i-v lies strictly between t_i and p, hence is in M, strictly greater than t_i. The z_i increase strictly. Backwards induction forces z_4=t5, z_3=t4, z_2=t3, z_1=t2: at each step the next larger z is known, so no other middle point is available. Let d=t1-v>0. Then t2=v+2d and t3=v+4d. Since (v,t1) is a saturated first-cut pair, d belongs to S and divides v. Therefore v+3d is another multiple of d, lies strictly between t2 and t3 (and hence in I), and belongs to G. It cannot belong to G because t2,t3 are consecutive in M. Contradiction.

Thus Hall holds for every S. Hall's marriage theorem gives all m matches. The Lean proof first proves this for integer lower endpoints and every A with cardinality at most ten, then transports the ten-element statement to every real x>=1 using the natural floor of x. This transport preserves both strict endpoints. No asymptotic, density, or heuristic input occurs. This resolves the ten-element variant; the general c=3 problem remains open.

## Pyramid -> bridge -> clone -> reflect
Inherited: the two-cut plan from #39, with its one-sided endpoint loss, not its proof status. New in this proof chain: split outer counts, saturation, next-multiple closure, backwards induction. Crossed in Lean: interval endpoints, difference injection, image-cardinality surjectivity, actual divisibility, next and intermediate multiples, Hall, and real-endpoint transport. `TenCore.lean` isolates `unique_deficiency` and `saturated_impossible`; `HallTransport.lean` supplies their arithmetic hypotheses and proves `fScale_three_ten`. The geometric countermodel satisfying successor closure in the selected larger-left column but missing the intermediate multiple proves why that intermediate hypothesis is indispensable to this arithmetic core. It does not satisfy full successor closure for every pair in L × M. No assumption that abstract nine-point shapes can arise arithmetically. Kernel certification establishes the formal statement, not historical priority or independent human review.

## Reproduction and status

The transport workflow `.github/workflows/erdos-650-ten-transport.yml` pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. It checks out the PR head itself, compiles `TenCore.lean` to an object, compiles `HallTransport.lean` with warnings treated as errors, and rejects transitive axioms outside the standard three. [Run 48980256561](https://github.com/Svyable/unsolved-math-lab/actions/runs/48980256561/job/150651197723) records proof commit `2f2b1223cbd50624d2420d905dd4817d50c2ff05`, successful compilation, both transport axiom reports, and both finite checker runs. The separate core audit and the default repository CI also passed at that commit.

The public named theorem is `Erdos650.fScale_three_ten`. The private `integer_matching` theorem covers every finite A of size at most ten. The all-real-x public theorem is the ten-element case; the broader all-real-x formulation in the written argument has not been exposed as a separate declaration.

```sh
# In the pinned environment, with TenCore and Mathlib on LEAN_PATH:
lean -DwarningAsError=true -o TenCore.olean TenCore.lean
lean -DwarningAsError=true HallTransport.lean
python3 check.py
python3 -O check.py
```

The checker passes 49,320 exact graph/matching controls in each mode. It includes integer and half-integer lower endpoints, the strict-right-endpoint example `N=10, A={10}, x=10` (available multiples 20 and 30, excluding 40), the empty graph, the unique deficient count profile, and the geometric null/perturbation pair. These are regressions, not an extrapolated proof of the all-real-x theorem. In the null shape `{10,11,12,13,15,19,27,43,44}`, every selected-column successor `2v-11` for `v` in `{12,13,15,19,27}` lies in the shape, but the required intermediate point 14 does not. The smaller-left successor `2*12-10=14` is also absent, so this is not a countermodel to full L × M closure. It demonstrates the need for the intermediate-multiple hypothesis in the selected-column core and is not an arithmetic counterexample.

The module currently repeats the `Erdos650.HasMatching` and `fScale` specification used by #99. Reconcile those declarations before importing both standalone files into one integrated library. This does not affect the isolated theorem or its audited imports.

Concurrent same-repository drafts [#113](https://github.com/Svyable/unsolved-math-lab/pull/113), [#124](https://github.com/Svyable/unsolved-math-lab/pull/124), and [#127](https://github.com/Svyable/unsolved-math-lab/pull/127) also cover ten and expose additional definition adapters. [#130](https://github.com/Svyable/unsolved-math-lab/pull/130) records a separate midpoint/opposite-corner argument through twelve. Their proofs and audit status are separate; this branch imports none of them and certifies only its stated ten-element theorem. There is no independent priority claim for these overlapping ten-point transports.
