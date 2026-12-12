# i origin: winding-phase counting model

Sven Dec 11 2026. Source repo audit + exact counting + enumeration + mechanisms.

## Verdict
**i not derived from uniform counting. i derived as operator/phase form from oriented perpendicular exchange + unitarity/spin choice.** Counting gives diffusion e^-S. e^{iS} inserted Wick rotation. Winding weight e^{iTheta/2} gives checkerboard/Dirac, coefficient alpha=1/2 selected by unitarity or spin structure, orientation sign choice. QM from scratch not achieved: Hilbert superposition, Born, entanglement, hbar/m scale postulated.

## Source repo
See source-audit.md. Papers honest conditional; least-action explicitly excludes quantum phases. Taxicab rotation: E Delta(X,Y)=(-Y,X)/N, dz/dtau=iz. Genuine J mechanism, expectation only.

## Exact counting
C_N generating (z+z^-1+w+w^-1)^N, Cov N/2 I, P_N~2/(pi N) exp(-|r|^2/N) parity. S=|r|^2/N central only; large deviation rate I(alpha). 3D exponent 3|r|^2/(2N). Typical v~c/sqrtN.
Propagator match requires a=2hbar/(mc), prefactor -i inserted, scaling obstruction coefficient wrong continuum. Amplitude e^{iS} Born uniform contradicts Gaussian count. Fixed-step Feynman phase common all lists, sum = count x common phase, no chirp. Uncertainty product mac/2 tuning only.

## Mechanisms
- Winding: weight exp(i alpha Theta). Reversal Theta=+-pi. alpha=1/2 => +-i checkerboard, full turn -1 spinor. Geometry gives family alpha anyonic; unitarity symmetric mixing S=[[a,z],[z,a]] forces Re(a*z)=0 phi=+-pi/2. Continuum only phi=+-pi/2 Dirac unitary; phi=0 tachyonic growth.
- J quarter-turn: R[N? oriented plane] J^2=-I, R[J]=C. Cyclic order chooses i vs -i. SO(2) phase rotation; angle halving Spin(2) extra.
- Signed counting: real interference, represents complex with two channels, no rotation/unitarity/Born derivation.
- Enumeration simulate.py: winding i^q return amp N10 1904 vs count63504 real symmetry, shell aniso .319 worse uniform .282. Checker i^rev return -2064-3440i aniso .100. Corner worse .765.

## Anisotropy/Lorentz
Probability front diamond axis/diag .707 all N, bulk diffusive isotropy O(1/N), Galilean.
Phase KG dispersion anisotropy axis-diag (ka)^2/48, no linear term parity. Planck lattice quadratic remnant below bounds; dimension-4 species c_i radiative stability binding 1e-18. Winding topological phase cannot cancel cos4theta; Symanzik counterterm tuning needed. Exact Lorentz finite a impossible local lattice.

## Prediction
Two histories same endpoint differing full winding: P=4a^2 cos^2(theta/2); theta=pi destructive P0, scalar constructive. Checkerboard r vs r+2 endpoint example |A|^2 25/256 vs real49/256 ratio25/49. Existing spin-1/2 2pi phase experiments already confirm theta=pi for electrons/neutrons; model must predict deviation theta-pi or winding dependence beyond spin to distinguish. No such quantitative deviation supplied; bounds on anyonic phase in matter interferometry constrain.

## Bell
Local list nonnegative setting-independent factorized CHSH<=2 exact. Need entangled joint amplitude, incompatible measurements, Born. No-signalling weaker, PR box4, QM2sqrt2. Counting single particle insufficient.

## Exact obligations revival
1. Derive superposition/Born or equivalent operational rules from exchange dynamics.
2. Fix alpha=1/2 + orientation + mass/reversal scale from microscopic rules, not unitarity assumed.
3. hbar, m, a,tau values; continuum propagator prefactor/delta/unitary.
4. Entanglement + measurement + no-signalling.
5. Universal c radiative stability, anisotropy cancellation.
6. Distinguishing prediction numeric vs existing bounds.

Files derivation.md source-audit.md simulate.py results.json
