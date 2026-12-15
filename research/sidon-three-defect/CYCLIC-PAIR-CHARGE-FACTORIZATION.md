# Cyclic pair-charge factorization: a spectral barrier

2026-12-10. Written analytic identity, not Lean-certified. Companion to RENORMALIZED-DIFFERENCE-DEFECT.md, OWNERSHIP-ESCAPE-DICHOTOMY.md and COMPARABLE-SCALE-OWNERSHIP.md. No contradiction or improved coefficient.

Use the established written renewal identities with nu=(1/2)dU on the positive half-line, sigma=nu-1_[0,infty)dt, h=U/2-t-1/3, g=h', and 2 int g(s)g(s+t)ds=h(t) for t>=0. Reflection of a measure is denoted tilde. Define the folded boundary charge q=sigma+tilde(sigma). It is an even finite real signed measure of total mass 2/3, with a unit atom at zero.

The conditional positive-half-line seam measure is

    J_*=2 nu*nu - U(t-1)dt.

Define the even cyclic pair correction

    H_* = delta_0 + J_* + tilde(J_*).

The first delta is the diagonal, whose normalized mass is k/sqrt(N)->1. The two copies of J_* at zero are intentional: they are limits from positive and negative distances respectively, each with mass 1/2. They give a second unit atom. The full identity is

    H_* = (8/3)dt + 2 q*tilde(q).                          (1)

Proof: the atoms on both sides are 2 at zero. For t>0, nu*nu has density
t+2 sigma([0,t]) plus the continuous density of sigma*sigma. Since sigma([0,t])=1/3+h(t), J_* has continuous density

    2t+4/3+4h(t)+2 (sigma*sigma)_ac(t)-U(t-1).

The density of sigma*tilde(sigma) at t>0 is (g(t)+h(t))/2 by the renewal correlation identity. Hence the right side of (1) has density

    8/3+2 (sigma*sigma)_ac(t)+2g(t)+2h(t).

Equality follows from g=U'/2-1 and U'=U(t)-U(t-1), since 2t+4/3+2h-U(t-1)-2g=8/3. Reflection gives the negative half-line. All expressions are a.e.; the only positive point of a jump is harmless.

**Consequence.** The necessary local cyclic spectral positivity test is automatically passed. For each smooth compactly supported complex test f, with tilde bar denoting conjugate reflection,

    integral (f*tilde(bar f)) dH_*
      = (8/3)|integral f|^2 + 2 ||f*q||_2^2 >= 0.

The reconstructed pair correction is therefore of positive type. This factorization explains why simply imposing nonnegativity of the pair spectrum will not contradict the renewal profile. It does not eliminate global finite-frequency constraints, higher-order spectra, or arithmetic ownership tests. In particular q is a signed boundary correction, not a constructed Sidon sequence.

The positive-order ownership escape theorem survives this barrier because it tests which pair owns a given difference, not the pair spectrum. Continue through the translation-packing intersection P_L intersect P_R; a new arithmetic constraint on that incidence structure is needed.
