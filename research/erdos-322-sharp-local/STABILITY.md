# Stack 2 — near-extremal moment quantization and geometric slack

Parent #170: certified at 926cb543e0ab27ee29b41f26446da79cb926663f, [kernel receipt](https://github.com/Svyable/unsolved-math-lab/actions/runs/49116409329/job/151087577392). Parent source remains untouched.

For different sorted triples of integer offsets a,b,c and d,e,f in [0,H] giving equal translated cube sums, suppose N >= 110656 and H^3 < 64N. Then the first moments agree and the second-moment difference is exactly -2 or +2. In the negative orientation the exact identity is

  sum_{x in (a,b,c)} (H-x)(4x-H)^2
  + sum_{x in (d,e,f)} x(4x-3H)^2
  = 3(H^3-32N-16H).

Reverse the orientation for +2. Every summand is nonnegative. This is a structural theorem for all collisions below the next moment shell, not only the constructed parametric examples.

Proof: the width regime implies 3NH^2+H^3 < N^2, hence the donor freezes the first moment. Equal second moments would force equality of the triples by three-moment rigidity; parity makes the second difference even. The two oriented slack identities rule out magnitude >=4, as that would require H^3 >=64N+32H. The proximity lemmas translate small individual slack into closeness to the Chebyshev extrema at H/4,H and 0,3H/4. In particular when the total slack is o(H^3), all normalized offsets approach these extremal sets. No occupancy classification or real-limit transport is claimed in Lean.

The exact six distinct family of #170 has second-moment gap 2 in magnitude. The explicit bound +16H is not assumed optimal beyond the leading constant. Historical priority of this structural formulation is unverified; established Chebyshev and moment-rigidity ingredients are credited in the parent. No parent Erdős conjecture resolved. AI-assisted.

New target: NovelFreeVariants.near_extremal_cube_structure. The independent exact-head audit includes the parent and the nine new declarations. Pending until job success; no status inherited.
