# QN-29: A sharp two-term law near orthogonal qubit probes

For equally weighted identifying qubit probes with overlap amplitude $0<c<1$, write $C(c)=\lim_{\epsilon\downarrow0}F(\epsilon)/\sqrt{\epsilon}$ for the diamond coefficient in [QN-23](QN-23-ZERO-GAP-TANGENT.md). Define $L(c)=2(1+c)^2/[c\sqrt{1-c^2}]$, the attained dissipative lower bound from [QN-28](QN-28-TWO-PROBE-DIAMOND.md). For every such c,

    L(c) ≤ C(c) ≤ sqrt(L(c)²+4/(1−c²)).

In particular $C(c)=2/c+4+O(c)$ as $c\downarrow0$. This pins down the first correction to the singular rate, even though the exact coefficient for small positive overlap remains open. Uniformly, the upper/lower ratio is at most √(17/16), since c/(1+c)²≤1/4. The bound includes arbitrary ancillas. QN-28 remains the sharper (exact) statement from its overlap cutoff onward.

## Proof

Use QN-28's bisector basis and Pauli operators X,Y,Z. The full tangent is a rate κ≥0 times the dissipator with jump (X+icY), plus a commutator with Hamiltonian (h_xX+h_yY+h_zZ). Let (D_U(B)=UBU^*-\{U^*U,B\}/2) and put (K_U(B)=-i[U,B]). As linear maps on all complex two-by-two matrices, direct expansion gives

    D_(X+icY)(B) = D_X(B) + 2c tr(B) Z + c² D_Y(B).

For the cross term, (XY=iZ), so ((X+icY)^*(X+icY)=(1+c²)I-2cZ). The coefficient of c is (i(YBX-XBY)+ZB+BZ); on (I,X,Y,Z) it takes values (4Z,0,0,0), respectively.

The coherent term around X must be combined with (D_X), not triangle-bounded separately. In the X eigenbasis the map κ(D_X)+(h_xK_X) kills the diagonal and multiplies the two off-diagonal entries by (-2κ\mp2ih_x). The off-diagonal projection (P=(\mathrm{id}-\operatorname{Ad}_X)/2) has diamond norm one: the triangle inequality gives at most one, and an equally weighted superposition of the two eigenstates gives trace norm one. Both complex multipliers have magnitude (2\sqrt{κ^2+h_x^2}), and their unit-modulus factors are implemented by conjugation by a diagonal unitary. Thus the combined term has diamond norm exactly that magnitude.

The translation (B\mapsto 2c\operatorname{tr}(B)Z) has diamond norm (4c): the partial trace is a channel and its diamond norm is one, and tensoring its output with (2cZ) multiplies the trace norm by (4c). A unit-trace positive input attains the bound. Unitary conjugation gives (\|D_Y\|_\diamond\le 2). The remaining commutator has diamond norm at most (2\sqrt{h_y^2+h_z^2}) by trace-norm ideal bounds for left and right multiplication, also after adjoining an identity ancilla.

The exact variance constraint is (a^2+b^2\le1), with

    a² = κ² c²(1−c²)+c² h_x²,       b² = h_y²+(1−c²)h_z².

Both κ and (\sqrt{κ^2+h_x^2}) are at most (a/[c\sqrt{1-c²}]). Hence the first combined term, the translation and the Y-dissipator cost together at most
((2+4c+2c²)a/[c\sqrt{1-c²}]=L(c)a). The remaining commutator costs at most (2b/\sqrt{1-c²}). Apply Cauchy–Schwarz to (a,b) for the stated upper bound; the pure jump product-input witness in QN-28 still attains (L(c)). In particular the explicit additive uncertainty is bounded by

    C(c) − L(c) ≤ c/[(1+c)² sqrt(1−c²)].

This follows by rationalizing the difference of the two bounds. As c tends to zero it is (O(c)), while (L(c)=2/c+4+3c+O(c²)). The value at c=0 is not obtained by plugging into these formulas: orthogonal probes are not identifying.

## Replay and scope

Run `node research/physics-counterexamples/small-overlap-diamond.mjs`. It checks the four Pauli basis identities exactly over Gaussian integers and runs 5,050 rational overlap checks and 126,250 budget checks. The underlying analytic norm proof is written, not Lean-certified or a laboratory claim. This does not determine the coefficient of c in the small-c expansion of (C(c)).
