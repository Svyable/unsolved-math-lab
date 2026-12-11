# i-origin winding-phase counting — derivation draft

## Exact counting
Word w length N over {R,U,L,D}, imbalance r=(R-L,U-D), v=cr/N.
Generating function: sum_w z^{r(w)} = (z1+z1^-1+z2+z2^-1)^N.
Count C_N(r)=coeff. Uniform prob P_N(r)=C_N(r)/4^N.
Each step mean0 cov (1/2)I2. CLT r/sqrt(N/2)->Normal, density ~ (1/(pi N)) exp(-|r|^2/N) on parity sublattice (spacing factor 2). So S=|r|^2/N, e^-S exact exponent shape, constants/parity omitted in slides. 3D six dirs cov(1/3)I, exponent 3|r|^2/(2N).

## Where i inserted
Counting gives nonnegative C_N(r). e^{iS} is not count, ratio, limit of counts: replacing -1 by i in exponent of asymptotic density is analytic continuation postulate. Free Schrödinger propagator K(x,t)=(m/2pi i hbar t)^{d/2} exp(i m|x|^2/(2 hbar t)); match S=|r|^2/N only if identify r<->x scaled, N<-> 2 hbar t/(m a^2) etc, prefactor/phase -i from determinant not counting. N quanta vs time: if N fixed particle property, no t evolution; if N grows with t, N is steps/time again. Dilemma exact.

## Winding phase
Turn q(w)=sum signed quarter turns cyclic. Weight i^{q}=exp(i pi q/2) geometric orientation. Enumeration N=4,6,8,10 return amp real by reflection symmetry: 36,112,548,1904 vs counts 36,400,4900,63504. Suppression interference-like but no complex propagator phase at r=0; axis max amp1. Shell anisotropy N=10 0.319 vs uniform0.282. Winding phase does not cancel anisotropy, worsens.
Signed (-1)^q: q parity? return amp=count all N tested, no effect aggregate.
Checker i^{reversals}: return amp complex N>=6 (-64+48i, -476-256i, -2064-3440i), shell aniso N10 0.100 lower. This is checkerboard route: phase per reversal postulated/derived from Dirac spinor rotation, continuum limit known.
Corner i^{corners}: real return, aniso0.765 worse.

## Mechanisms verdict preliminary
- Orientation gives U(1) weight naturally IF histories are vectors/rotations summed, but summation over histories + Born |amp|^2 are QM postulates not counting.
- SO(2) internal: complex structure J, J^2=-1 from quarter-turn operator on direction pairs; derives i as operator, not scalar weight choice. State space becomes 2-component spinor; evolution unitary must be postulated/derived from reversibility+locality (quantum walk).
- Signed counting gives real amplitudes, interference yes, complex phase no; equivalent real QM restriction, fails general phase/Bell optimal? Real-amplitude QM network constraints.
- Cyclic order: characters of Z4 are 1,i,-1,-i; choosing nontrivial character is choosing i. Counting alone selects trivial character.
