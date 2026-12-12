# QN-30: Exact diamond risk for every pair of nonorthogonal qubit probes

This closes the small-overlap interval left by [QN-28](QN-28-TWO-PROBE-DIAMOND.md). In the ideal equal-weight two-probe model of [QN-23](QN-23-ZERO-GAP-TANGENT.md), let \(c=|\langle\psi_+,\psi_-\rangle|\), \(0<c<1\). The worst diamond distance at survival loss at most \(\epsilon\) is
\[
 F(\epsilon)=\frac{2(1+c)^2}{c\sqrt{1-c^2}}\sqrt\epsilon+O_c(\epsilon).
\]
The bound includes arbitrary ancillas. A single dissipative jump attains the leading term with a product input. In particular \(C(c)=2/c+4+3c+O(c^2)\) at the orthogonal endpoint. This is a written proof with a finite exact polynomial sign replay, not Lean-certified, reviewed, or a hardware prediction.

## Proof

Pin the tangent problem and its exact loss ellipsoid to QN-23/28. QN-24 gives the stated remainder once the tangent norm is optimized. Put \(s=\sqrt{1-c^2}\), \(p=cs\), \(k=(1+c)^2\), \(u=1+c^2\), \(v=2+c\), and \(K=k/p\). The tangent has jump \(X+icY\) at rate \(\kappa\ge0\) and Pauli Hamiltonian coefficients \(h=(h_x,h_y,h_z)\). Its loss budget is \(a^2+b^2\le1\), where
\[
 a^2=\kappa^2p^2+c^2h_x^2,\qquad b^2=h_y^2+s^2h_z^2.
\]
QN-28 already proves the answer for \(c\ge c_0\) with \(c_0<1/4\) (the cubic is strictly increasing and positive at \(1/4\)). Below, prove the bound for \(0<c\le1/4\).

As in QN-28 it suffices to bound every negative Rayleigh quotient of the output on a pure system–ancilla input. For unit input and witness let \(z\in[0,1]\) be their overlap amplitude; put \(q=\sqrt{1-z^2}\). Suppose a negative Rayleigh quotient has magnitude \(R\ge K\). By the Pauli decomposition in [QN-29](QN-29-SMALL-OVERLAP-DIAMOND.md), the \(X\) dissipator and \(X\) commutator together contribute at most \(\sqrt{\kappa^2+h_x^2}\le a/p\) to this magnitude. Translation and the \(Y\) dissipator together contribute at most \((2c+c^2)\kappa\). The transverse Hamiltonian contributes at most \(2zq\,b/s\), by orthogonal projection of the witness as in QN-28, not the full Hamiltonian norm bound. Thus with \(\delta=a/p-\kappa\ge0\),
\[
 K(1-a)+cv\delta\le 2zq\,b/s .
\]
Since \(1-a\ge b^2/2\), bounding each cost separately and completing the square yield
\[
 b\le 4c zq/k,\qquad \delta\le 2z^2q^2/(skv).
\]
The \(b=0\) case satisfies the first bound without division. Now
\[
 |h|^2 \le z^2q^2\left(\frac{4}{ckv}+\frac{16c^2}{k^2s^2}\right),
 \quad
 \kappa\ge\frac{1-4c^2/k^2}{p}-\frac{1}{2skv}.
\]
Indeed \(c^2h_x^2=(a-\kappa p)(a+\kappa p)\le 2p\delta\). For the lower bound on \(\kappa\), normalize the loss budget to equality from the outset: every nonzero tangent has strictly positive cost, and scaling all coefficients up until \(a^2+b^2=1\) only increases a positive \(R\). Then \(a=\sqrt{1-b^2}\ge 1-b^2\) and \(z^2q^2\le 1/4\).

The original QN-28 Rayleigh estimate, which uses the full jump rather than decomposing it, gives \(R\le\kappa(uz^2+2cz)+2zq|h|\). Since \(k-(uz^2+2cz)\ge(u+c)q^2\) and \(\kappa k\le K\), for \(q>0\) this forces
\[
 \kappa(u+c)\le 2\sqrt{\frac{4}{ckv}+\frac{16c^2}{k^2s^2}}.
\]
For \(q=0\) the original inequality already gives \(R\le K\).

The last displayed inequality contradicts the lower bound on \(\kappa\). To check this, multiply by \(p>0\). The lower side is at least
\[
 (1+c+c^2)\left(1-\frac{4c^2}{k^2}-\frac{c}{2kv}\right)>0
\]
(the two subtractions total at most \(1/4+1/16\)). Square the resulting sides and clear the positive denominator \((2k^2v)^2\). The required strict sign is
\[
 P(c)=\big[(1+c+c^2)(2k^2v-8c^2v-ck)\big]^2
      -64c(1-c^2)k^3v-256c^4k^2v^2>0 .
\]
At \(c=1/4\) this is positive; in the open interval use \(c=t/(4(1+t))\), \(t\ge0\). All 15 coefficients of \(4^{14}(1+t)^{14}P(t/(4(1+t)))\) are strictly positive; the leading one also proves \(P(1/4)>0\). The attached BigInt replay constructs them from the factorized formula. Consequently no quotient can exceed \(K\). QN-28's product-state lower bound completes the proof.

## Replay and scope

Run `node research/physics-counterexamples/full-overlap-diamond.mjs`. The exact check covers the polynomial sign on the whole interval, not a sampling argument. The analytic tangent and arbitrary-ancilla argument are in the paper trail linked above; the replay does not certify those steps. The source model is [Lin–Li](https://arxiv.org/html/2611.40682v1); no priority claim. The restriction to equal weights applies to the exact curve; the separate global optimum among weighted two-probe menus was proved in QN-28.
