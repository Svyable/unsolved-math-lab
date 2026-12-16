# Erdős #650, length 3N: ten matches by saturated-column doubling

**WRITTEN unconditional variant proof; Lean core candidate.** No claim of historical novelty, no Palomar intake, no change to FC research status. AI-assisted. The exact variant is not the original solved 2N problem.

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
Inherited: the two-cut plan from #39, with its one-sided endpoint loss, not its proof status. New: split outer counts, saturation, next-multiple closure, backwards induction. Crossed in writing: interval endpoints, difference injection, divisibility, Hall. Lean core isolates unique_deficiency and saturated_impossible; the exact f3 transport and independent review remain unverified. The geometric countermodel satisfying next-multiple closure but missing the intermediate multiple proves why the divisibility input is indispensable. No assumption that abstract nine-point shapes can arise arithmetically.

## Reproduction and status
lean -DwarningAsError=true research/erdos-650-ten/TenCore.lean
python3 research/erdos-650-ten/check.py
python3 -O research/erdos-650-ten/check.py

Dedicated CI uses Lean 4.36.0 core and exact head; it checks five axiom reports. Local Lean unavailable. The checker is a finite regression, not a proof of the all-real-x theorem. Next flip: import/refactor the existing pinned Mathlib Hall proof, split its product codomain into separate left/right, transport surjectivity and next-multiple closure into saturated_impossible (or directly use a sorted Finset), and prove f3 10 = 10 in exact repository toolchain. Only then promote the exact theorem to PURE. Next mathematical target: 11, whose deficient profiles no longer force full left saturation.
