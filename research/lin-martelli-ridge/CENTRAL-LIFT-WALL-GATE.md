# Central-lift equations for regular degree-eight wall covers

**Result (written reduction and exact finite replay).** Let X be the genuine
128-chamber Lin–Martelli manifold (arXiv:2610.15698, §2.2). No coorienting regular
D8 or C4×C2 cover of X has its intermediate Klein four cover among the 35
four-sheeted subcovers of the degree-16 Hurwitz refinement in
[COORIENTED-RFRS-COVER.md](COORIENTED-RFRS-COVER.md). This does not exclude other
Klein four quotients or settle symplecticity.

## Fixed-quotient reduction

Fix an epimorphism χ=(a,b):Γ=π₁X→F₂². In coordinates (a,b,c), the deck law
adds coordinates mod 2 and adds κ((a,b),(a′,b′)) to the last coordinate.
Use κ=ab′ for D8 and κ=aa′ for C4×C2. The central order-two element is
z=(0,0,1); squaring a lift of u adds κ(u,u) in the center. Both extensions
are nonsplit: some u has κ(u,u)=1. Consequently every lift of χ is
surjective. The usual cup-product obstructions are a∪b and a∪a, respectively.

For a wall subgroup H and its side character w, compute the image of (χ,w).
* If w factors through χ on H, every lift factors w through its deck image.
* Otherwise a lift coorients this wall only if the factor character on the
  deck image takes z to 1: there is h∈ker(χ|H) with w(h)=1, and its image
  must be z. Hence κ(u,u)=0 for every u∈χ(H), since characters kill squares.
  For D8, χ(H) must lie in one of the two coordinate axes; for C4×C2 it
  must lie on a=0. In all these cases κ vanishes identically on the allowed
  projected subgroup, including on distinct arguments. Thus w must have
  the form c|H + λ∘χ|H for a linear character λ on F₂². This condition is
  also sufficient for coorientation. There is no exceptional-set guessing:
  the first factor-through test determines exactly which walls need the
  central character, before looking for c.

This gives a finite, exact feasibility test for each χ. Use an ambient
finite 2-complex including the wall 1-skeleta (subdivide or replace wall
edges by based paths in the chamber complex). Choose projected edge labels
inducing χ, for example with a spanning-tree gauge. Put a binary central
unknown on each unoriented edge, using the inverse law to read labels
backward: c(e⁻¹)=c(e)+κ(χ(e),χ(e)). The central coordinates of a composite
path are the sum of its edge unknowns plus a known κ term. Impose zero on
face boundaries; on each second-case wall impose
w=c+λ∘χ on a generating set, with two extra binary unknowns for λ per wall.
All equations are linear over F₂. A solution gives a genuine deck
representation by face flatness and the generating-set test on walls; a
coorienting lift gives a solution by choosing gauges on vertices. The
unsubdivided chamber dual 2-skeleton has 128 vertices, 7,680 edges and
23,040 square relations. We have not assembled or solved the general
ambient system; the result below rejects the listed quotients before that.

## Exact fixture test

Use the quaternion facet numbering, seven-bit published coloring and four
Hurwitz coset indicators of the previous certificate. Let γ_i be the
augmented eleven-bit color of facet i. The mod-2 parities of words in the
link of i give exactly the linear span L of the augmented neighbor colors:
arbitrary subsets are realized by words, without any assumption that the
neighbor generators commute. The image of (χ,w_i) is obtained by taking
the elements of L with zero original color and side 0, and the elements
of γ_i+L with zero original color and side 1, then applying the two
quotient characters to the four extra bits. This is the image for every
component of type i because these χ are restrictions of ambient
facet-parity characters, invariant under Coxeter conjugation. The full
eleven-bit rank and coorientation of the full degree-16 refinement are
checked as controls.

There are 210 ordered independent pairs of nonzero characters on F₂⁴
(35 planes, six ordered bases per plane). Every ordered pair has at least
52 facet types with (0,0,1) in the image of (χ,w_i) **and** a projected
element whose lift squares to z, for each deck law separately. Hence each
choice already violates the necessary wall condition, irrespective of
whether its global cup obstruction vanishes. No choice of basis evades it.

Run `node research/lin-martelli-ridge/central-lift-wall-gate.mjs`. The exact
replay checked 1,024 associativity triples, every subgroup containing z
against the square obstruction, and all ordered character pairs. The
group/geometry proof is written, not Lean-certified here. The minimum
coorienting degree remains in {8,12,16}; for regular covers it remains
in {8,16}. Next: choose Klein four quotients involving non-Hurwitz
characters, apply the square filter before attempting the affine lift
system, and keep irregular eight-sheeted covers separate.
