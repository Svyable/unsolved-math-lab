# Quaternion deck groups cannot coorient the Lin–Martelli walls

**Theorem.** Let X be the genuine closed hyperbolic 128-chamber manifold in [Lin–Martelli §2.2](https://arxiv.org/html/2610.15698v1#S2.SS2). In every connected regular cover of X with deck group the quaternion group Q8, some lift of a Coxeter wall is one-sided.

## Backward skeleton and proof

Use the exact chamber, stabilizers H_i, side characters w_i, and the 19-vertex unequal-side witness graph from [the four-sheet certificate](FOUR-SHEET-COORIENTATION.md). Write ρ for the deck quotient π₁(X) → Q8. If all lifts are two-sided, the kernel of ρ on H_i lies in the kernel of w_i: a wall loop in the deck kernel lifts closed and consequently cannot reverse its lifted wall's sides. Thus each side character factors through ρ(H_i).

For each graph vertex i the finite fixture finds an independent pair containing i (in fact at least two). For such a pair (i,j), the two characters on H_i ∩ H_j factor jointly through ρ(H_i ∩ H_j) and give an epimorphism to the Klein four group. Every proper subgroup of Q8 is cyclic, so ρ(H_i ∩ H_j) = Q8. In particular ρ(H_i) = Q8 for **every graph vertex**, regardless of which independent pair certified it.

Every nonzero character Q8 → F₂ kills the central involution (it is a square). There are exactly three possible nonzero characters, the nonzero characters of Q8/{±1}. Label each graph vertex by its descended side character. Every edge already has a loop in the two wall stabilizers with unequal side values. Its single image in Q8 proves that the two labels are unequal. This gives a proper three-coloring, contradicted by the existing 19-vertex certificate. The extra edge requirement used to put its witness into the canonical Klein group in S₄ is not needed in Q8, but we reuse that same graph.

This proof does not require the quotient by the center to coorient **all** walls. Indeed the fixture has 20 one-sided facet types not covered by the independent-pair incidence test, and a wall image restricted to the center could have a nonzero character there.

## Replay and remaining cases

`node research/lin-martelli-ridge/four-sheet-coorientation.mjs` now checks the incidence condition, Q8 subgroup and character enumeration, the 36-edge contradiction (106 search nodes), and the 19 deletion controls. The arithmetic replay was executed exactly in JavaScript. The geometric/factoring argument is written, not Lean-certified or externally refereed. Regular cyclic degrees were already excluded; the dihedral, abelian noncyclic and irregular degree-eight cases are not excluded here.

For degree 12 with three orbits of size four on a joint stabilizer, the image of that joint stabilizer is a single diagonal Klein group: each point stabilizer is the same kernel of the side pair. The resulting Klein subgroups need not coincide across independent pairs. As a first test, their closed-star intersections do not force equality by full side-rank on either pair: zero of the 3,160 pair comparisons passes that test. A 12-point joint orbit also remains possible a priori. No new obstruction to general irregular degree 12 and no symplecticity consequence is claimed.
