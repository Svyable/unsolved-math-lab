# A coherent phase can spoof a Glennie null without changing the projective calibration

**Source and scope.** Use the 864-term sequential statistic in Luke Hutchison's [Octonionic Reality, §8](https://github.com/lukehutch/gr-qc/blob/03addc805fe08255f4f100843e837d25ed42f249/06_octonionic_reality/octonionic_reality_full.tex#L1460-L1495), and distinguish the [associative algebraic null](https://github.com/lukehutch/gr-qc/blob/03addc805fe08255f4f100843e837d25ed42f249/06_octonionic_reality/lean/OctonionicReality/GlennieQutritProtocol.lean#L57-L92) from the operational null. The paper already warns that faulty filters can produce a false positive and analyzes incoherent leakage. This is an exact example with a **coherent**, fixed, context-independent error on an ordinary complex qutrit. It does not defeat phase-sensitive process calibration or every internal control; it neither refutes the ideal null nor tests a device.

## Exact fixture

For a real vector w let H(w)=I−2wwᵀ/(wᵀw). Take A=diag(1,−1,0), B=D H(1,2,2) A H(1,2,2) D*, D=diag(1,i,1), and C=H(1,1,2) A H(1,1,2). All three matrices are Hermitian with spectrum 1,−1,0. All filters and preparations are ideal except the successful outcome for S=A², the coarse-grained (+ or −) filter. Replace its Kraus operator S by K=diag(c+is,1,0), with c²+s²=1, and leave its complementary outcome ideal. Use this same instrument every time this projector occurs. Then K*K=S, the outcome probability is exactly the ideal value for every input, and the successful state remains in S. The rejected state remains in its complement. Both basis eigenstates are left unchanged, and the off-diagonal coherence in the accepted subspace changes only by the unit phase c+is, not in magnitude. This is an ordinary quantum instrument, not a modified state space or a setting-memory model.

The score is
$
 Q(c,s)=\frac{11584(1-c)+20608s}{531441}.
$
The ideal instrument gives zero. At the rational phase (c,s)=(9999,200)/10001 the false score is exactly 4144768/5314941441, about 0.000780. Reversing A and B negates the score even with the fault. With the same error inserted during the pulse the score has no idle-time dependence. Thus the sign flip, repeatability, single-filter probabilities, and magnitude-only coherence checks do not jointly imply a null.

## Why the expression is exact

Each of the 864 terms is a rank-one preparation, four unnormalized Kraus updates, and a rank-one readout. Follow the source's coefficients: ±1 for preparation and readout, (+1/2,−1/2,−1/2,+1/2) for the four first filters, (2,2,−1) for each of the subsequent three filters. Subtract the two orders of the final A/B pair. For this fixture a term uses S at most once, including after exchanging A and B. Conjugation by K is affine in c and s on the unit circle: the populations are unchanged and the two off-diagonal entries are multiplied by c±is. The whole score is affine there. The exact evaluations at (1,0), (0,1), (0,−1) are 0, 32192/531441, −9024/531441; these fix both coefficients. An independent evaluation in the replay contracts the three signed filter maps instead of enumerating their terms.

Not every control passes. At c=0,s=1 the A→P± tests and C=A, C=B give zero, but replacing B or C by their original rank-one eigenprojectors gives nonzero values (see replay). We make no claim for the paper's other two-generator fixtures. Phase-sensitive readout also detects this error: prepare (e₁+e₂)/√2 and read out (e₁+i e₂)/√2 after the filter. The success probability of that readout changes from 1/2 to (1−s)/2, conditional on the coarse filter whose success is certain for this input. An in-phase readout similarly gives (1+c)/2. Measuring both quadratures directly calibrates both terms of the spurious score in this model. The paper's separate per-term probability-drift bound remains valid if independently established.

## Replay and boundary

Run `node research/physics-counterexamples/glennie-phase-kick.mjs` from the repository root. BigInt fractions checked 27,648 weighted probability terms across 16 rational phases and both orders, including actual probability bounds and binary diagnostics. `lean/GlenniePhaseKick.lean` checks the magnitude-preserving rotation, phase reversal, quadrature identity, and small-phase rational score on Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 with warnings as errors and only standard axioms. Matrix products and the four-stage probability enumeration are exact arithmetic, not Lean-checked. No priority or hardware claim.

**Next gap:** determine which complete family of rank-one replacement controls certifies the null for all fixed repeatable instruments in dimension three, or find a fixed instrument matching all specified controls beyond this restricted calibration.
