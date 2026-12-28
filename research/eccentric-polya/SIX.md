# Six estimates for eccentric rings

Held work against #217 at 92efa237. These are component theorems for
THIN-RINGS.md and BRIDGE.md. The planar Neumann conjecture remains open
here. Frequencies are counted strictly, starting with the constant mode.
[The variational index bounds](RING.md) use shorter cells and a separate
low-frequency construction to remove the lower cutoff.

1. **Phase.noLoss**. The corrected angle θ−t+(cos(2θ)−1)/(12t)
   is nondecreasing along the affine phase equation. Its correction
   vanishes at a Dirichlet start and is nonpositive everywhere, hence
   θ(b) ≥ b−a on every truncation a > 0. Phase.crossings gives distinct
   interior hits by continuity. [Physical shooting](PHYSICAL.md) now
   proves the actual affine form bound C₀ = 1 for both endpoint
   choices, with turning points and either slope sign.
2. **Dividend.affineSurplus**. On [η,1−η], with continuous density A on
   [0,1] in 1±η², the integrated excess over the action is at least
   (1−2η)(1/2−ε)−2/(Xη) given the shifted ceiling lower bound.
   The reciprocal-speed losses telescope at integer crossings. Tangent
   bounds are integrated directly from the square root. Dividend.quarter
   takes η = ε = 1/64, X ≥ 1024, and outside contribution ≥ −9/128.
   Dividend.neumannQuarter obtains the same from the normalized phase
   equation with slope ≤ 1/2048 in modulus and the endpoint count.
   Shoot.neumannLaw proves the positive affine Neumann crossing law.
   **Box.separation** and **Box.mixed** build the mixed trial spaces.
   **Box.glue** adds the dimensions across zero-trace cuts.
3. **Thin.annulus** constructs the two real parameters and checks both
   circle inequalities after clearing the inverse automorphism denominator.
   **Thin.stripHeight** gives H ≤ 4h(1−a) for h ≤ 1/8. **Thin.distortion** bounds
   first and second directional derivatives of log scale by 5/(1−a) and
   28/(1−a)² when both direction components have modulus at most one.
   **Thin.minorant** gives a single affine lower comparison on a cell
   of coordinate radius L ≤ (1−a)/20 with error ≤ 312(L/(1−a))².
   **Ring.total**, **Ring.perimeter** and **Coordinates.energyEq** give
   the summed budgets and conformal energy transport. See [RING.md](RING.md).
4. **Miller.ofSectors** constructs DiskLaw, the input to Miller.readSound
   and Miller.through300, from the top inequalities, recurrence, sector
   decomposition and local interlacing. The identity includes the radial
   1+z₁, angular multiplicity two, and an exact terminal correction.
   Accepted comparisons still use Clear. No assertion resolves unaccepted
   thresholds. Spectral completeness and the Bessel hypotheses remain open.
5. **Rectangle.sixth** proves S(X) ≥ X²/4 + X/6 for every X > 0.
   Each unit interval contributes at least one sixth of the height drop
   in excess of its area, including an interval crossing the cutoff.
   **Rectangle.mixed** handles both frequency regimes from separated
   count inputs with L₀ = 2²¹, δ = 1/32768 and c = 1/32.
   **Rectangle.cellConstants** translates the minorant errors to a
   relative bound with B = 43910096366862336, h₀ = 2⁻⁴³.
   **Thin.smallerBox** uses C ≤ h₀Y⁴ and 48BC³ < 5cY for h₀ ≤ 1/2.
   A violation forces 2k < CY¹⁸. **Rectangle.cutoff** specializes
   this with Y = 13525000000000000000 C³ for C ≥ 1. This still
   requires Thin.Inputs with the specified constants.
   No explicit disk remainder constant or unconditional K is claimed.
6. **Analytic.angularPos** discharges Angular.pos using radialMass for
   strictly interior holes and any degree. Each stored coordinate has
   coercivity a−b. **Analytic.angularObstruction** checks the scalar
   obstruction for the full pure angular space from k=301 on. At r=1/2,
   d=0 the top cosine has energy πn² log 2 and mass 3π/8 by direct
   integration (this last identification is external). It violates the
   required trial bound. This says nothing adverse about other trial
   spaces or the eigenvalue. A combined middle-radius cover remains open.

Run replay-six.sh from the pinned mathlib checkout with lake env bash.
It checks the new modules and their local imports independently. It does
not regenerate the Miller tables or run the original strip computation.
