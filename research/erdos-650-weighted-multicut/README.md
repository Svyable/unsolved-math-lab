# Erdős 650: four-block matching through nineteen

Status: **all four modules have passed local Lean kernel compilation with standard axioms** at the pins below. A fresh isolated replay of source commit `81f5439f21ba464d815cb4290de81cc96d9e1de4` passed all four Lean builds, four Python runs, the exact 25-name axiom audit, and the source guard. The proof files and workflow are unchanged by the receipt-only documentation commit. Hosted CI is recorded separately; a queued CI run is not a passing run. No proof status is inherited from another approach. Priority is not established. AI-assisted.

## Exact target

For every natural number $N$, every finite set $A\subseteq\{1,\ldots,N\}$ of at most nineteen distinct strides, and every real $x\ge1$, there is an injective map $b:A\to\mathbb N$ such that

$$
x<b(a)<x+4N,\qquad a\mid b(a)\quad(a\in A).
$$

Equivalently, for the explicitly defined `HasMatching` / `fScale` interface in FourHall.lean, $f_4(m)=m$ for every $0\le m\le19$. The endpoint theorem is `Erdos650.WeightedMulticut.fScale_four_nineteen`; the geometric statement is `full_matching_four_nineteen`. The source constructs the actual neighborhood and applies Hall; it does not assume a matching or an inventory certificate.

This is a finite-cardinality, uniform in $N,x$, unconditional variant. The original $2N$ problem is covered by van Doorn–Li–Tang, [arXiv:2603.28636](https://arxiv.org/abs/2603.28636). General scales and arbitrary cardinalities are not resolved here.

## Backward proof from Hall

Work first in the integer window ($k,k+4N$). For each Hall subset $S\subseteq A$, let $s=|S|$ and let $G$ be all its multiples in this window. Split $G$ at $k+N,k+2N,k+3N$, with cardinalities $a,b,c,d$. The first three blocks are right-closed; the last excludes $k+4N$.

1. **Cut injection.** The consecutive multiples bracketing a cut determine their stride by subtraction. Hence $s\le ab$, $s\le bc$, and $s-1\le cd$. Only stride $N$ can lose the last witness. Integer pair-sum bounds establish Hall for all $s\le18$. FourHall.lean includes the complete finite-set and real-window transport for that range.
2. **Nineteen deficient profiles.** If $s=19$ and $|G|\le18$, the adjacent inequalities leave exactly ($(4,5,4,5)$,$(4,5,5,4)$,$(4,5,6,3)$,$(5,4,5,4)$,$(5,4,6,3)$).
3. **Recover the boundary loss.** A lost last witness requires $N\in S$ and $N\mid k$. Shift the first cut left by one. Its two block counts are $a-1,b$, and the other eighteen strides inject into their product. The inequality $18\le(a-1)b$ contradicts every listed profile. Thus the final cut actually carries all nineteen strides; only the first, second and fourth profiles remain.
4. **Use the arithmetic progression.** The closed prefix ((k,k+3N]) lies inside the open $4N$ window. Split its middle block at the midpoint into counts $i+j=b$, and let $e$ count strides with just one middle hit. Consecutive multiples give
   $$
   e\le ac,\quad 38\le ai+jc+e,\quad19\le ai+e,\quad19\le jc+e.
   $$
5. **Charge midpoint collisions to the same outer grid.** Swapping opposite corners turns repeated midpoint sums into repeated outer differences. Distinct strides still occupy distinct differences. The resulting budget is
   $$
   4e\le\min(a,c)(ac-e)+6b.
   $$
   Combined with step 4, this excludes all three remaining profiles. The middle and outer sets are the same actual sets throughout.
6. **Finish the quantified theorem.** Hall gives an injection for every input set through nineteen. Set $k=\lfloor x\rfloor$ to transport into the real open interval. A finite-cardinality upper bound proves the exact value of $f_4(m)$.

The opposite-corner mechanism is a donor from PR #130, exact source commit `2b6d02a1108ce898a26bfc9c0df38b37adc6b898`, `research/erdos-650-half-cut/HalfCut.lean`. ClosedTriple.lean reproves its application with the right-closed prefix needed here. FourHall's interface and Hall scaffold trace to same-repository PR #99 at `4911121d8841980d9af4215ecae12a4990db9c3b`. The new contribution in this branch is the four-block endpoint repair and the complete nineteen-point transport. Global literature priority remains unverified; no external proof code is copied.

## Files and certification gate

| File | Named result / responsibility |
|---|---|
| MulticutCore.lean | Original three arithmetic declarations; previously audited at the old head |
| FourHall.lean | Actual Hall neighborhood, all cases through eighteen, real floor transport, exact scale interface |
| ClosedTriple.lean | Actual right-closed inventory, opposite-corner bound, five profiles, scalar contradictions and twenty count wall |
| FourNineteen.lean | Exceptional stride repair, full Hall theorem through nineteen, `fScale_four_nineteen` |
| check.py | Original 488,250 occupancy / 46,952 interval controls |
| check19.py | 190,331 actual inventories, 10,915 exceptional endpoint cases, scalar census, intentional endpoint mutation |

The workflow pins Lean `v4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. It builds all four files in dependency order with warnings as errors, rejects proof escapes, and checks exactly 25 transitive axiom receipts against `propext, Classical.choice, Quot.sound`. It runs both Python controls normally and under `-O`, and preserves logs with a source-hash manifest. The local checks compiled the exact proof bytes with all 25 requested receipts. Read the run attached to the current commit for hosted CI status; no hosted pass is claimed while that run is queued.

The deterministic nineteen replay has also passed independently in V8 and in Python `-O`. Finite replay is a falsification control, not the unbounded theorem. A wrong open-$3N$ truncation at $N=1,k=0,S=\{1\}$ is intentionally rejected.

## Reproducible local receipt

The exact source replay used Lean 4.33.1, mathlib and all eight package heads at the recorded pins, and a new proof directory with no earlier proof-module build products. All eight commands exited 0. The transitive audit found only subsets of `propext`, `Classical.choice`, and `Quot.sound`; two numerical witnesses require no axioms.

- [Source, dependency, command and axiom manifest](verification/local-manifest.json)
- [All 25 raw axiom receipts](verification/audit.log)
- [Original finite controls](verification/check.log) and [optimized replay](verification/check-optimized.log)
- [Nineteen-point controls](verification/check19.log) and [optimized replay](verification/check19-optimized.log)

The ordinary and optimized outputs have identical hashes. These files certify the local source replay at `81f5439f21ba464d815cb4290de81cc96d9e1de4`; they do not assert that GitHub Actions has completed.

## Bounded duplicate audit

The live arXiv record for 2603.28636 displayed only v1 (30 March 2026). Its exact interval extension is 2 <= c < 3. The current author source [Woett/Lean-files at 64f0ff5](https://github.com/Woett/Lean-files/blob/64f0ff5a89f7e1deaff80f2af07d42e1649cd569/ErdosProblem650.lean) and [Tang's notes at 2765a99](https://github.com/QuanyuTang/erdos-problem-650/tree/2765a99b062e446f0f316dcf62ed01c207cb0c31) yielded no exact duplicate in the inspected statements. PR130 supplies the same-repository 3N result through twelve and is a credited donor here.

Related later leads [arXiv:2607.10431](https://arxiv.org/abs/2607.10431) and [arXiv:2607.26450](https://arxiv.org/abs/2607.26450) surfaced during the audit. Their complete primary texts could not be retrieved in this turn, so they remain uncleared for exact-result and method overlap. This is a newly checked extension in this repository, not a claim of established global priority. No external proof implementation was copied.

## Exact remaining wall

At twenty, the scalar profile
$$
(a,b,c,d;i,j,e)=(4,5,6,4;2,3,14)
$$
has total nineteen marks, satisfies all three full adjacent capacities, and satisfies the first three-block midpoint inventory. `twenty_inventory_wall` records this as a count witness. **It is not an arithmetic counterexample.**

The next proof must link the two overlapping three-block inventories, strengthen their collision budgets, or use a further arithmetic restriction. Reusing the first inventory alone cannot prove the twenty case. Reusing its scalar obstruction at nineteen without the actual divisor/Hall transport would also be insufficient.

No merge or Palomar submission is part of this change.

## General weighted bound (written proof, beyond the current Lean scope)
For integers t>=3, m>=0, every set A of m positive integers at most N, and real x>=1, let f_t(m) be the largest number universally matchable to distinct multiples in (x,x+tN). Then f_t(m)=m when m<=4 floor(t^2/4)+1. For t=2k, k>=2, f_t(m)=m also when m<=4k^2+k.

### Written general-scale proof
Take a nonempty subset S of A, s=|S|, and partition its neighborhood into t blocks, left-open and right-closed except the last block, which is open on the right. Let x_i be the counts. At the cut c=x+iN, a divisor a gives the pair (a floor(c/a), a(floor(c/a)+1)). The first member is strictly greater than c-a>=c-N, the second at most c+a<=c+N, and the pair determines a by its difference. All cuts satisfy x_i x_{i+1}>=s except possibly the last, where only a=N can be lost and x_{t-1}x_t>=s-1. If s=1, there is a multiple in the interval.

For s>=2 let X be the sum of odd block counts, Y the sum of even block counts, K=floor(t^2/4). Put edge weights 1 on odd edges, 0 on even edges for t=2k. For t=2k+1 put w_{2j-1}=k-j+1,w_{2j}=j for j=1..k. In each case the weighted incident degree is constant separately on odd and even vertices. If W=sum w, the odd marginal is W/ceil(t/2) and even marginal W/floor(t/2). By Cauchy-Schwarz,
 (sum w_i sqrt(x_i x_{i+1}))^2 <= (W/ceil(t/2))*X*(W/floor(t/2))*Y.
The left side is strictly greater than W^2(s-1) (a positively weighted nonfinal edge exists), so XY>K(s-1). Thus g=|Gamma(S)|=X+Y has g^2>4K(s-1). A Hall failure g<=s-1 requires s>4K+1. Hall proves the first claim.

For even t=2k, disjoint pairs also give g >= (k-1) ceil(2 sqrt(s))+ceil(2 sqrt(s-1)). If 4k^2+2<=s<=4k^2+k, both ceilings are >=4k+1, giving g>=4k^2+k>=s. Together with the first claim, Hall proves the second claim. In particular f_4(18)=18, f_5(25)=25, f_6(39)=39.


