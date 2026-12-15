# Erdős 278: endpoint refinement as actual finite coverage

## Result and scope

EndpointRefinement.lean supplies the one-coordinate transport step from arbitrary endpoint labels to injective labels. It is independent of the matching identity and optimization work in PR136.

Let X be a finite set of assignments to every coordinate except the one being changed. Let V be the finite set of values of that coordinate, and S a finite set of incident edges. For each edge e, active(e,x) says whether its other-coordinate condition holds at x. The flag whole(x) says that some nonincident cylinder already covers that outside assignment.

For a label function f:E→V, the actual covered set in X×V is

\[
C_f=
\{(x,v):x\in X,\ \operatorname{whole}(x)\}
\cup
\bigcup_{e\in S}\{(x,f(e)):x\in X,\ \operatorname{active}(e,x)\}.
\]

The Lean definition cylinderUnion is this union of finite products, not a symbolic polynomial or an assumed coverage number.

**Main theorem, cylinderUnion_card_le:** if g is injective on S, then

\[
|C_f|\le |C_g|.
\]

There is no hypothesis that f is already proper, and no restriction on correlations among the outside activity predicates. Nonincident cylinders remain present through the whole-fiber term.

**Capacity corollary, exists_injective_refinement:** if S.card ≤ Fintype.card V, there exists g which is injective on S, agrees with f outside S, and satisfies the same actual covered-cardinality inequality. No separate nonemptiness assumption on V is needed; the given f supplies the preserved labels off S.

## Written proof

Fix an outside assignment x and let

\[
T_x=\{e\in S:\operatorname{active}(e,x)\}.
\]

If whole(x) holds, every value of V is covered for both labelings. Otherwise the covered values are exactly f(T_x) and g(T_x). Since g is injective on S and T_x⊆S,

\[
|f(T_x)|\le |T_x|=|g(T_x)|.
\]

Each fiber's covered cardinality therefore cannot decrease. Fibers belonging to different outside assignments are disjoint, so their cardinalities add. The source proves this exact cardinal decomposition and separately identifies the fiber representation with the original union of cylinders.

For the capacity corollary, choose a subset of V of size |S| and an equivalence from S to that subset. Use that equivalence as g on S and set g=f off S. The equivalence gives injectivity; the main theorem gives the coverage inequality.

## Formal interface

Namespace: Erdos278Refinement.

- image_card_le_of_injOn: the finite-image donor.
- fiber, mem_fiber, fiber_card_le: exact fiber semantics and inequality.
- covered, mem_covered, card_covered: the actual product-space fiber union and its exact cardinal decomposition.
- covered_card_le: monotonicity after adding disjoint fibers.
- activeAt, cylinderUnion, mem_cylinderUnion: the original union of cylinders.
- cylinderUnion_eq_covered: equality of the two set representations.
- cylinderUnion_card_le: the main actual covered-cardinality theorem.
- exists_injective_refinement: existence from the coordinate-capacity inequality, preserving labels off S.

The type assumptions are decidable equality on the edge, outside-assignment and coordinate-value types, and Fintype V. The outside domain and edge set are finsets, so their ambient types need not be finite.

## Falsifiers and controls

Three small Lean decide examples use one outside assignment and two Boolean coordinate values:

1. Two active incident edges with distinct labels cover two points.
2. A constant replacement covers only one point. This falsifies an extension that omits injectivity.
3. If a nonincident cylinder covers the whole fiber, coverage remains two even with constant incident labels.

These examples use kernel reduction, not native_decide. A finite diagnostic is not a proof of the universal theorem; the theorem's proof is the fiber decomposition and finite-cardinality argument above.

The capacity condition is used to establish existence of an injective replacement. It is not assumed in cylinderUnion_card_le, whose input already supplies such a replacement. The file does not claim that the original covered set is a subset of the refined covered set; the conclusion concerns cardinality.

## Pin, imports, and verification gate

Target toolchain: Lean 4.33.1.

Mathlib pin: 0df444a360eaa60ab8c11dca51a86af692955474.

Direct imports:

- Mathlib.Algebra.BigOperators.Group.Finset.Basic
- Mathlib.Algebra.Order.BigOperators.Group.Finset
- Mathlib.Data.Fintype.EquivFin

Relevant lemma signatures were read at that exact pin: card_image_of_injOn, card_biUnion, sum_le_sum, exists_subset_card_eq, and Finset.equivOfCardEq.

**Current state: uncompiled candidate.** No successful kernel receipt or axiom audit has yet been obtained in this task. The local Mathlib tree lacks the required compiled dependencies. Remote CI is the intended build gate. Do not mark this verified until that gate passes.

Suggested replay in a project with the pinned dependency:

    lake exe cache get Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Data/Fintype/EquivFin.lean
    lake env lean EndpointRefinement.lean

The source contains axiom-print commands for:

- Erdos278Refinement.cylinderUnion_card_le
- Erdos278Refinement.exists_injective_refinement

It declares no custom axiom and contains no unfinished proof. The expected ordinary classical infrastructure must be checked from the actual printed axiom report; no axiom result is claimed in advance.

## Attribution and remaining wall

Endpoint refinement and local saturation are donor mechanisms. StanfordLeanClub's Erdős 278 v12 Theorem 4.1 and Michael Schroeder's local-saturation framework already contain this mathematical viewpoint. This is an independently written formal transport component, not a claim of a new splitting principle.

- [Stanford v12 source](https://github.com/StanfordLeanClub/erdos-problems/blob/08fc6786e3c0ac6667756df24ce6158bf03e3d67/problems/278/paper/current/erdos278_paper.md).
- [Schroeder publication v1](https://michaelschroeder.ai/research/Erdos278/erdos-278-publication-v1.pdf), Theorem A and Section 4.

The file does not yet iterate refinement over every graph vertex, identify proper-label cylinder intersections with graph matchings, derive the exact finite-product optimum, prove CRT transport, or prove the arithmetic density bound. These remain separate bridges. Dividing both covered counts by a common positive ambient cardinality gives the corresponding uniform probability inequality, but that normalization is not yet formalized here.

**THEOREM:** injective replacement of endpoint labels at one coordinate cannot decrease the cardinality of the actual union of cylinders, including nonincident whole fibers.

**FALSIFIER:** without injectivity, two distinct covered values can collapse to one.

**EXACT WALL:** pinned build and axiom audit, then graph-wide iteration and the matching-polynomial/CRT interfaces.

**SHA:** the subtask creates source blobs only. Blob identifiers are not proof-commit identifiers.
