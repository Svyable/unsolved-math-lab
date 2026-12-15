# Sharp ten-progression bound on a four-by-four midpoint grid

## Exact finite theorem

Let L,R,B be finite sets of natural numbers with |L|=|R|=4 and |B|<=4.
Assume every element of L is less than every element of R. Let S be a
finite indexed family of triples (u_a,v_a,z_a) with u_a in L, v_a in B,
z_a in R and u_a+z_a=2v_a. Assume the directed gaps z_a-u_a are pairwise
distinct. Then |S|<=10.

The constant is attained:
L={0,2,4,10}, R={20,22,28,30}, B={11,12,15,16}.
All ten midpoint-admissible endpoint pairs already have distinct gaps,
namely {10,12,16,18,20,22,24,26,28,30}.

Declaration: Erdos650SharpFour.midpoint_grid_four_by_four_le_ten.
The public high_clashes_four lemma supplies the actual-fiber upper bound.
sharp_witness and repeated_gap_control use ordinary kernel reduction.

## Proof, backward from eleven

Suppose at least eleven triples exist.

1. Distinct selected gaps force at least eleven occupied difference fibers
   in the same sixteen-cell grid L x R. Every such fiber has size at most four.
2. If n_y is the size of a nonempty difference fiber and F counts the
   fibers of size four, then
   1+3*1_(n_y=4)<=n_y and n_y^2+3<=4*n_y+3*1_(n_y=4).
   Summing the first inequality gives D+3F<=16, where D>=11 is the number
   of occupied fibers. Hence F<=1.
3. Summing the second inequality gives C+16+3D<=64+3F, where
   C=sum_y n_y(n_y-1) counts ordered equal-difference collisions.
   Thus C<=18.
4. For midpoint fibers, 5d<=d^2+6 gives at least
   4|S|-6|B|>=44-24=20 ordered collisions.
5. Two distinct triples with the same midpoint give opposite corners with
   the same difference. The existing corner map is injective because the
   selected gaps are distinct. Therefore the same outer grid must have
   at least twenty collisions, contradicting its upper bound of eighteen.

The Lean candidate derives both sums from the actual finite fibers.
It does not assume an abstract histogram in place of the geometric object.

## Falsifiers and boundaries

Replacing ten by nine is false by the explicit sharp witness.

Deleting distinct gaps is also false. The sets
L={0,2,4,6}, R={20,22,24,26}, B={12,13,14,15}
give twelve midpoint-admissible endpoint pairs with repeated gaps.

The sharp ten-row geometry can be placed in the open 3N construction:
add 12 to L, 24 to R, 18 to B, and take k=1,N=21. It then occupies the
correct left, middle and right thirds. It still does not satisfy all
actual divisor/multiple requirements. This is a falsifier of a proposed
purely geometric cap of nine, not a counterexample to the Hall problem.

The independent Python replay checks both witnesses, that strict-third
embedding, and every histogram of sixteen cells with at least eleven
nonempty fibers of capacity four. Its maximum collision count is eighteen.

## Relation to the thirteen-row program

The original scalar relaxation had 51 profiles. The separate sparse-midpoint
inequality in HalfCut.lean removes 10, leaving 41. This theorem additionally
excludes the three no-loss 4x4 profiles with c=11, leaving 38 in that same
specified relaxation when its bound is applied. The no-loss c=10 profile
survives, and the sharp witness proves that its pure midpoint geometry
cannot be ruled out by strengthening this cap to nine.

The remaining Hall obstruction must also carry the multiple-middle-hit
rows on the same endpoints, and must meet actual divisor arithmetic.
Neither the sharp grid theorem nor its witness supplies that bridge.
The parent proof through twelve, the new grid theorem, and a full
f_3(13)=13 theorem have different scopes.

## Validation and attribution

Current source status at preparation: complete written proof and uncompiled
Lean candidate. No kernel success is inherited from HalfCut.lean or from
the parent PR.

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are pinned in
the dedicated workflow. It runs two fresh Lean processes per module,
treats warnings as errors, and checks four exact SharpFour declaration
names for only propext, Classical.choice and Quot.sound (or no axioms).
The source contains no unfinished proof term or custom axiom.

The collision count, midpoint lower bound and opposite-corner map are
adapted from HalfCut.lean at 94438986e3237d24616ca9cc1d456561792df3da.
The added step counts the actual full-size fibers, giving 18 rather than
the coarse upper 20 in the critical case. This is a finite instance of the graph-restricted sum–difference problem:
four values of each endpoint and four values of the sum, while the
selected differences are distinct. Katz–Tao's Theorem 1.1 gives the general
bound N^(11/6), which permits twelve at N=4; its N^(7/4) statement requires
a further projection absent here. The midpoint/corner identity and energy
method are established donors. The exact finite constant ten was not
located in the bounded sources checked; historical priority remains open.

Primary sources:
- https://arxiv.org/pdf/math/9906097
- https://terrytao.wordpress.com/2025/11/19/sum-difference-exponents-for-boundedly-many-slopes-and-rational-complexity/

Reproduction: python3 -O research/erdos-650-half-cut/check_sharp_four.py,
then the pinned exact-head workflow.

THEOREM: at most ten distinct-gap midpoint triples; ten is attained.
FALSIFIER: cap nine fails, and dropping distinct gaps admits twelve.
EXACT WALL: current kernel audit, then actual multiple-hit and divisor
closure in the surviving thirteen-row Hall configurations.
