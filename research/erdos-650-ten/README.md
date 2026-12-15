# Erdős #650, length 3N: Hall matching and a global inventory bound

**Global extension:** [INVENTORY.md](INVENTORY.md) describes the new all-size neighborhood inequality, exact partial-Hall rank condition, and all-real Good/f3 consequences in Inventory.lean. The three ten-point proof files below remain unchanged from certified head `cd4bcde1a5a0b15225df7ba08328137208201289`; [its dedicated CI passed](https://github.com/Svyable/unsolved-math-lab/actions/runs/48980523870). The new extension has its own exact-head gate and does not inherit that certificate.

## Baseline: ten matches by saturated-column doubling

**WRITTEN unconditional variant proof; complete Lean transport candidate with exact-head verification.** No claim of historical novelty, no Palomar intake, no change to FC research status. AI-assisted. The exact variant is not the original solved 2N problem.

## Statement pin and scan
Use the definition Good / f3 in [formal-conjectures PR #39](https://github.com/Svyable/formal-conjectures/pull/39), head 493c3e827a32acf1d48e3c0b4da81e5c98a88cff, research/erdos-triple/Triple.lean, and the corresponding fScale 3 definition in [lab PR #99](https://github.com/Svyable/unsolved-math-lab/pull/99). Our target: for every natural N, every A subset of {1,...,N} of cardinal m<=10, every real x>=1, there is an injective choice of distinct multiples b(a) in the **open** interval (x,x+3N), a|b(a). Consequently f3(m)=m for all m<=10, in particular f3(10)=10. The upper bound is simply the size of A.

Literature: van Doorn, Li, Tang, *Optimal bounds for an Erdős problem on matching integers to distinct multiples*, arXiv:2603.28636v1 (https://arxiv.org/abs/2603.28636), original 2N formula and 3N direction; https://www.erdosproblems.com/forum/thread/650?order=oldest discusses the 3N distinction. Public exact f3(10) and Palomar search found no matching entry, but registry and literature completeness are not established. Previous #39 and #99 stop at 9. No claim of priority.

## Proof (all real x>=1)
For a subset S of A, let G be the union of its positive multiples in I=(x,x+3N). Split G into L=(x,x+N], M=(x+N,x+2N], R=(x+2N,x+3N); denote sizes l,m,r and s=|S|. Suppose Hall fails, so l+m+r<s<=10.

For each a in S, use the consecutive multiples u<=x+N<u+a straddling the first cut, where u=a floor((x+N)/a). Since 1<=a<=N, u>x and u+a<=x+2N. The map a -> (u,u+a) into L×M is injective because difference recovers a. Thus s<=lm. At the second cut the same construction maps every a<N into M×R (the last endpoint is strict); the sole possible omission is a=N. Hence s<=mr+1. Checking m=0,...,9 (or elementary integer inequalities) gives the unique Hall-deficient profile s=10,l=r=2,m=5. This finite check is in the Lean core and Python checker. In particular the first-cut injection is onto L×M.

Write L={u<v}, M={t1<t2<t3<t4<t5}, R={p<q}. Every pair (w,t) in L×M therefore has difference a=t-w in S, with a|w and a|t, and a<=N. Its next multiple 2t-w=t+a is strictly above t and at most x+3N. It cannot equal x+3N: equality forces t=x+2N and a=N, hence w=x+N. Necessarily t=t5 and w=v (because u<v<=x+N). But the saturated pair (u,t5) would then have difference t5-u>N, impossible. Thus all these next multiples belong to G.

For t5 the two distinct successors 2t5-v<2t5-u are above t5, so they exhaust R and p=2t5-v, q=2t5-u. For i<5, z_i=2t_i-v lies strictly between t_i and p, hence is in M, strictly greater than t_i. The z_i increase strictly. Backwards induction forces z_4=t5, z_3=t4, z_2=t3, z_1=t2: at each step the next larger z is known, so no other middle point is available. Let d=t1-v>0. Then t2=v+2d and t3=v+4d. Since (v,t1) is a saturated first-cut pair, d belongs to S and divides v. Therefore v+3d is another multiple of d, lies strictly between t2 and t3 (and hence in I), and belongs to G. It cannot belong to G because t2,t3 are consecutive in M. Contradiction.

Thus Hall holds for every S. Hall's marriage theorem gives all m matches. No asymptotic, density, or heuristic input occurs. This resolves the ten-element variant in writing, not the general c=3 problem.

## Pyramid -> bridge -> clone -> reflect
Inherited: the two-cut plan from #39, with its one-sided endpoint loss, not its proof status. New: split outer counts, saturation, next-multiple closure, backwards induction. Crossed in writing: interval endpoints, difference injection, divisibility, Hall. TenCore isolates unique_deficiency and saturated_impossible. Ten.lean now supplies the interval, saturation, divisibility and Hall transport; Target.lean proves identity with the pinned Good/f3 definitions. Certification attaches to a successful exact-head audit, never to this written argument alone. Independent novelty review remains open. The geometric countermodel satisfying next-multiple closure but missing the intermediate multiple proves why the divisibility input is indispensable. No assumption that abstract nine-point shapes can arise arithmetically.

## Full Lean transport and reproduction

The full proof is split into three files.

- **TenCore.lean:** finite profile and backwards doubling contradiction, inherited from PR #109 at `0cb0945ed538bfffbc2b3cc6662be0b7b6958eb7`.
- **Ten.lean:** independent extension of the two-cut proof in lab PR #99, `4911121d8841980d9af4215ecae12a4990db9c3b`. It proves integer Hall matching, transports it to every real `x >= 1`, and proves `Erdos650.fScale_three_eq_of_le_ten`.
- **Target.lean:** copies only the `Good` and `f3` definitions from formal-conjectures research/erdos-triple/Triple.lean at `493c3e827a32acf1d48e3c0b4da81e5c98a88cff`. The proved `good_iff_scale` and `f3_eq_fScale` bridges give the exact target `Erdos650Three.f3_ten : f3 10 = 10`, and all `m <= 10`. No theorem is imported from that research file, and no code from the unlicensed classical 2N port is used.

The remaining endpoint step is explicit: first-cut saturation plus the smaller left point proves every middle point is strictly below the second cut. Therefore all next multiples remain strictly below the open right endpoint. For the larger left column, backwards doubling gives consecutive gaps `d,2d`; divisibility supplies the excluded intermediate multiple `v+3d`. No closure or Hall estimate remains an assumed premise in the target theorem.

### Certification gate

The initial source is a full implementation candidate, not a transferred certificate. The dedicated workflow checks out the PR head itself and uses:

- Lean **4.33.1**;
- Mathlib **0df444a360eaa60ab8c11dca51a86af692955474**;
- fresh copies of all three sources, compiled with warnings as errors;
- fourteen named axiom reports, allowing only `propext`, `Classical.choice` and `Quot.sound`;
- explicit rejection of proof escapes in source;
- the independent checker under normal Python and `python3 -O`.

For an already pinned Mathlib checkout with the listed imports cached:

```sh
python3 research/erdos-650-ten/verify.py /path/to/mathlib4
python3 research/erdos-650-ten/check.py
python3 -O research/erdos-650-ten/check.py
```

The verifier prints the source commit and source SHA256 values. The workflow stores its log as `erdos650-ten-audit`. A successful run certifies precisely that head; a green core-only run is insufficient.

Controls include integer and half-integer interval starts, the strict `x=N=10` endpoint (only 20 and 30 are allowed multiples of 10), the unique deficient profile, and the geometric doubling countermodel that omits the indispensable intermediate-multiple condition. These controls are regressions, not the proof of the unbounded N or real-x quantifiers.

The original 2N problem remains outside this contribution. Mathematical novelty, independent priority review, the sharp general 3N problem remains an open obligation; no Palomar or upstream action is authorized by this package.
