# A rational saddle test for the two-atom Hardy branch

This targets the remaining case in [TWO-ATOMS-THEOREM.md](TWO-ATOMS-THEOREM.md)
for the sharp lower Hardy constant. The two-atom **zero-dust edge** cannot
win: it is exactly the dimension-two Gaussian optimization. The known
dimension-two inequality `H⁴ ≤ (H¹)*`, cited in
[Kovalev §6, (6.2)](https://arxiv.org/html/2607.17373v1#S6), gives
$M_2=\pi^2/8$ by the compact reduction (equality at the identity);
[Davis's strict witness](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/)
beats that bound. The one-atom/dust edge was solved separately.

## Stationary points with two unequal atoms and positive dust

Write $b_{\rm in}=(\sqrt{s},1,\sqrt{y})$ for the input, where $s>0$ and
$0<y<1$. In the formulas below the scalar B is not this vector.
As in the two-atoms proof, let U=v² under the probability measure
proportional to $e^{-sv^2/2}(1+v^2)^{-3/2}(1+yv^2)^{-1/2}\,dv$.
Define

    a = EU,  B = E[(1+U)/(1+yU)],  m = EU²,
    P = 1+yB²+s(1+a)²,  w = 1+a−B.

If A(x) is the Laplace transform from the prior stationarity proof, the
ratios A(0)/A(1) and A(y)/A(1) are 1+a and B, and the squared gradient
norm is A(1)²P. Subtract the dust support equation from each atomic
support equation and divide by A(1)³. The residuals are

    F = 2−aP,   G = 2y B³−wP.

Equivalently F=R=0 at a stationary point, with R=y a B³−w, because
$G=(w/a)F+(2/a)R$. In particular the moment coordinates determine the
original variables exactly at every interior critical point:

    y = w/(aB³),
    s = [(3−a)B−(1+a)]/[aB(1+a)²],
    P = 2/a.

These are necessary identities, not an assertion that any formal solution
for a,B comes from the Gaussian integrals.

## Rational Jacobian, with no quadrature at a specified point

Set $j=(B-1)/(1-y)$ and $J=w/y$. These are the expectations of
$U/(1+yU)$ and $U(1+U)/(1+yU)$, respectively. The v³ integration by
parts gives (m=(B-a)/s-a). For
$K=E[(1+U)U/(1+yU)^2]$, integrate the derivative of
$v e^{-sv^2/2}(1+v^2)^{-1/2}(1+yv^2)^{-3/2}$.
It gives $B=sJ+j+3yK$, so $K=(B-sJ-j)/(3y)$.
Differentiation under the integral (positive s,y) therefore yields

    a_s = −(m−a²)/2,     B_s = −(J−aB)/2,
    a_y = −((a−j)/y−aj)/2,  B_y = −(3K−Bj)/2.

Differentiate P, F and R using these derivatives, keeping s,y independent
until the critical-point evaluation. Hence the Jacobian determinant
$D=F_sR_y-F_yR_s$ at a critical point is rational in a,B.

**Sign test.** $D>0$ forces a saddle. Indeed the gradient of V with
respect to the input is $4H\operatorname{diag}(b_{\rm in})$ times the three
support residuals, with the dust residual zero after subtracting
the dust support constant. Here H is the Hessian of the Gaussian norm
N, and $Hb_{\rm in}=0$ by homogeneity. The matrix H is strictly positive
on the orthogonal complement of the input: its quadratic form is the
expectation of the squared perpendicular component of
($v_* ,Z_1v_1,Z_2v_2$) divided by the radius. Since both normals are
nonzero almost surely, zero implies v is parallel to the input.
Thus the minor on rows dust,small and columns large,small equals
$-\sqrt{s}$ times the strictly positive dust,small principal minor,
using $Hb_{\rm in}=0$ and the large coordinate 1. Changing the active
row variables from (√s,√y) to (s,y), applying the column factors
$1,\sqrt y$, and normalizing by A(1)³ all contribute positive
factors. At a zero of the residuals the derivatives of these factors
do not contribute. Replacing G by R contributes another positive
factor since $G=(w/a)F+(2/a)R$. Consequently the Hessian determinant
of V in (s,y) has sign $-D$.

## Certified local exclusion and residual task

A floating quadrature scout suggests a stationary point near
(s,y)=(0.0001336442,0.4264358); that scout is not an existence proof.
The exact interval replay proves $D>1/100$ at **every** stationary
point with moment coordinates in the rational box

    1.210610170 ≤ a ≤ 1.210610230,
    1.235944980 ≤ B ≤ 1.235945040.

Thus no critical point in that box can maximize V. The replay uses
directed BigInt interval arithmetic, substituting the rational
stationary formulas before bounding D, with no numerical moment
estimate used for acceptance. Run `node research/hardy-matrix-upper/two-atom-saddle.mjs`.
The zero-dust exclusion and saddle criterion are written mathematics,
not Lean-checked. A global enclosure must still exclude or bound
all other interior critical points. In particular the box does not
certify existence or uniqueness of an interior point, the global
optimum, or historical priority.
