# Direct split-tail bound for the Hardy dual

The middle-strip proof of [Kovalev's upper inequality (6.6)](https://arxiv.org/html/2607.17373v1#S6) previously bounded the dual by optimizing a moment slice, padding the tail with zeros, and taking a diffuse-tail limit. **None of those steps is needed for that bound.** The same rational-probe formula follows directly in every finite dimension. [HardyDirectDual.lean](lean/HardyDirectDual.lean) checks the certificate.

## Finite direct proof

Write the nonnegative squared spectrum as a pinned weight \(m\) and tail weights \(b_i\). Put \(S=\sum_i b_i\), \(L=(\sum_i b_i^2)^{1/2}\). When \(L>0\), take arbitrary nonnegative probe parameters \(x,y\) and set
\[
 z_0=x,\qquad z_i=y b_i/L.
\]
There is no condition \(x+y\le1\) or \(\sum z_i=1\). For a real trial vector \(a\) and arbitrary nonnegative squared spectrum \(\beta\), weighted Cauchy–Schwarz gives
\[
 (\sum_j a_j\sqrt{\beta_j})^2\le
 (\sum_j(1+2z_j)a_j^2)(\sum_j\beta_j/(1+2z_j)).
\]
For \(A=\sum a_j^2\), \(R=\sum z_j a_j^2\), \(U=\sum z_j^2\), \(V=\sum a_j^4\), the second inequality follows from the identity
\[
 (1+2U)(A^2+2V)-(A+2R)^2
 =2\sum_j(a_j^2-Az_j)^2+4(UV-R^2)\ge0.
\]
Here \(UV-R^2\ge0\) is finite Cauchy–Schwarz. With the chosen probe, \(U=x^2+y^2\) exactly. Since \(0\le b_i\le L\), the tail contribution satisfies
\[
 \sum_i\frac{b_i}{1+2yb_i/L}
 = S-\frac{2y}{L}\sum_i\frac{b_i^2}{1+2yb_i/L}
 \le S-\frac{2yL}{1+2y}=S-L+\frac L{1+2y}.
\]
Combining the two inequalities gives the fourth-power bound for the Gaussian dual (the spectral pairing over \((A^2+2V)^{1/4}\)):
\[
 \left(\frac{\sum_j a_j\sqrt{\beta_j}}{(A^2+2V)^{1/4}}\right)^4
 \le (1+2x^2+2y^2)
 \left(\frac m{1+2x}+\frac L{1+2y}+S-L\right)^2.
\]
The Lean theorem is written without the division by the trial quartic, so it includes a zero trial vector. In the middle strip \(S>0\) and \(L>0\); with \(L=S q\) this is exactly the expression already consumed by the box checker. Nothing about optimality of these probes is being claimed.

The proof also displays the exact slack in the tail replacement: the bound \(S-L+L/(1+2y)\) exceeds the original reciprocal sum by
\[
 \frac{4y^2}{L^2(1+2y)}\sum_i
       \frac{b_i^2(L-b_i)}{1+2yb_i/L}.
\]
This slack identity follows by subtraction and is written here but not a separate Lean declaration. It is positive for \(y>0\) and at least two positive tail weights. The certificate does not need this gain.

## Verified scope

`dual_probe`, `tail_probe`, and `split_tail_fourth` all passed Lean 4.33.1 with warnings as errors and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; all three list only standard Lean axioms. The analytic lower comparison is checked separately in [PinnedMoment.lean](lean/PinnedMoment.lean). This removes the limiting argument from the large-dimensional dual proof; it does not kernel-check the finite box checker, the other dimension regimes, or the singular-value and spherical normalization bridges. Those remain separate verification tasks. No external referee or priority claim.
