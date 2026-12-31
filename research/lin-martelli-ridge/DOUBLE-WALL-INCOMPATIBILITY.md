# At least 100 wall components survive every double cover

**Theorem.** For the genuine closed 128-chamber hyperbolic manifold X in
[Lin–Martelli, §2.2](https://arxiv.org/html/2610.15698v1#S2.SS2),
in every two-sheeted cover, at least **100 of its 160 one-sided Coxeter
wall components** have a one-sided lift. Thus at most 60 of these base
components can be made entirely two-sided by a single double cover.
Connectedness of the cover is not required. The previous general
degree-not-divisible-by-four obstruction gave 60 affected components.

## Exact character test

For a wall component W, write H_W for its common-basepoint stabilizer
in the fundamental group of X, and w_W for the homomorphism from H_W
to F₂ describing the action on the two normal sides. A double cover
has sheet monodromy chi with values in S₂ = F₂. A loop in H_W fixing a
sheet lifts closed in that lift of the wall. Thus all lifts of W are
two-sided exactly when the kernel of chi restricted to H_W is contained
in the kernel of w_W. For a one-sided wall, w_W is nonzero, so this
condition is equivalent to chi restricted to H_W equaling w_W.
In particular, two one-sided components cannot both be cooriented if
they meet and their side characters disagree on a common stabilizer.

Use the type indices and seven-bit colors in
[WALL-ORBIT-DIVISIBILITY.md](WALL-ORBIT-DIVISIBILITY.md).
For adjacent types i and j, if color(i) is in the span of the colors
of the common neighbors, choose a word on those neighbors with
color(i) and append reflection i. This word has zero total color,
stabilizes both mirrors, flips side i, and preserves side j.
Interchanging i and j gives another sufficient condition. Unlike
the earlier four-divisibility gate, this test needs only one of
the two side vectors (1,0) and (0,1), not both. Run it at each
chamber color x, keeping edges only between one-sided components.
The resulting graph has 160 vertices and 580 distinct certified edges.

## Finite certificate

The replay checks a partition of all 160 vertices into 40 triples
and 20 pairs. Each group is a clique of pairwise incompatible walls.
Any double cover coorients at most one wall component in each group.
The disjoint groups guarantee at least 40 × 2 + 20 = 100 affected
components without double counting. The replay checks all 140
edges used by the partition against the exact quaternion fixture,
not against an externally supplied list of graph edges.

The lower bound is not claimed optimal for actual covers. A
pairwise-compatible collection need not be realized by one global
monodromy character.

## Consequence beyond degree two

Every cover whose finite monodromy group has cyclic Sylow 2-subgroups
(in particular every cyclic cover, of any degree) still has at least
60 affected components. In the earlier common stabilizer with
independent side characters, if both walls coorient, the kernel of
the action on any orbit lies in the common orientation kernel.
Consequently the induced orbit-action group surjects onto F₂².
It is a quotient of a subgroup of the full finite monodromy group.
Having cyclic Sylow 2-subgroups passes to subgroups and quotients,
whereas F₂² fails it. Apply this obstruction to the earlier 60
disjoint pairs. In particular a degree-four solution, if regular,
must be a Klein-four cover, not a cyclic one.

## Replay and scope

Run `node research/lin-martelli-ridge/double-wall-incompatibility.mjs`.
The coloring and partition replay are exact; the group and geometry
are a written proof, not Lean-certified or externally reviewed.
This does not decide whether a noncyclic degree-four cover coorients
all the walls, or whether the manifold or a cover is symplectic.
