# QN-34: Exact system-only optimum at fixed overlap

## Specification

Continue [QN-33](QN-33-FIXED-OVERLAP-ANCILLA.md) with the pure dissipative ideal qubit tangent, \(H=0\), \(L=X+icY\), \(0<c<1\), jump weight \(\kappa>0\), overlap \(z\in(0,1)\), and \(u=1+c^2\). QN-33 gives the ancilla value \(\kappa z(uz+2c)\). We now solve the product-state problem exactly, as the unique root of a scalar monotone equation, and determine its approach to the ancilla value near \(z=1\). No experimental channel or global entanglement advantage is claimed.

## Geometry of the product constraint

Write \(M=(zI+(a+ib)\cdot\sigma)/2\) with real vectors \(a,b\), and put \(\beta=\sqrt{1-z^2}\). The rank-one, nuclear-norm-one constraints are equivalent to \(|a|=1, |b|=\beta, a\cdot b=0\): use \(\det M=0\) and \(\|M\|_F^2=1\). Conversely every such matrix is a pair of unit system vectors with overlap \(z\). Put \(t=-a_z\). The objective divided by \(\kappa\) is
\[
 z(uz+2ct)-[(a_x-cb_y)^2+(b_x+ca_y)^2].
\]
It suffices to consider \(z\le t\le1\), because \(t=z\) can have zero penalty and smaller \(t\) loses strictly against it even with zero penalty.

Let \(Q\) be the planar compression of \(aa^\top+bb^\top\), with eigenvalues \(\lambda_+\ge\lambda_-\). The square-bracket penalty is a weighted trace \(\operatorname{tr}(\mathrm{diag}(1,c^2)Q)\) minus \(2c\) times the oriented area of the two planar projections. Choosing orientation and planar rotation minimizes it to \((c\sqrt{\lambda_+}-\sqrt{\lambda_-})^2\): align the larger eigenvalue with the \(c^2\) coefficient, and choose positive orientation. The area magnitude is \(\sqrt{\det Q}\). The min-max principle gives \(\lambda_+\ge\beta^2\), since the top-two eigenspace of the original matrix meets the plane. A planar unit vector perpendicular to the projection of \(b\) gives \(\lambda_-\le1-t^2\). Write \(s=\sqrt{1-t^2}\le\beta\). If \(c\beta>s\), these inequalities give the lower bound \((c\beta-s)^2\); equality occurs at \(a=(s,0,-t)\), \(b=(0,\beta,0)\).

If \(c\beta\le s\), vary \(b/\beta\) from the normal to the \(a,Z\)-plane to the vector in that plane perpendicular to \(a\). In the first position \(\sqrt{\lambda_-/\lambda_+}=s/\beta\); in the second the determinant is zero. A positive largest eigenvalue and continuity give an intermediate ratio \(c\). After planar alignment the penalty is zero. This also supplies the claimed witness at \(t=z\). Thus the exact minimum penalty for \(t\ge z\) is \((c\beta-\sqrt{1-t^2})_+^2\).

## Solve the remaining scalar problem

The gain increases up to \(t_0=\sqrt{1-c^2\beta^2}\) where the penalty starts. On \((t_0,1)\) the penalty derivative \(2t(c\beta/\sqrt{1-t^2}-1)\) is strictly increasing from zero to infinity. The unique maximum is specified by
\[
 c\beta=(1+cz/t_*)\sqrt{1-t_*^2}.
\]
The exact system-only value is \(\kappa[z(uz+2ct_*)-(c\beta-\sqrt{1-t_*^2})^2]\). With \(c=z=3/5,\kappa=1\), the product value lies between 1.14717391 and 1.14717393, versus the exact ancilla value \(756/625=1.2096\).

In particular, as \(z\uparrow1\) with \(c\) fixed, the gap divided by \(\kappa(1-z^2)\) tends to \(c^3/(1+c)\). Indeed \(t_*\to1\), \(s_*/\beta\to c/(1+c)\), and \(1-t_*=s_*^2/(1+t_*)\). Substitute into \(2cz(1-t_*)+(c\beta-s_*)^2\). This sharpens the fixed-overlap separation; both models still agree at the globally optimal overlap \(z=1\) when \(H=0\).

## Replay and remaining gap

The exact Python replay checks the planar penalty bound on rational orthonormal frames, exact equality on explicit planar frames in the positive-penalty strip, and rational enclosures for the displayed value. It supplements the written proof; no Lean or historical-priority claim. Next: introduce a nonzero Hamiltonian and decide whether the fixed-overlap gap can persist after the outer maximization, not just on a prescribed slice.
