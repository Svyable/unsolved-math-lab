# Six estimates for eccentric rings

Held work against #217 at 92efa237. These are component theorems for
THIN-RINGS.md and BRIDGE.md. The planar Neumann conjecture remains open
here. Frequencies are counted strictly, starting with the constant mode.

1. **Phase.strictBudget**. The corrected angle θ−t+(3 cos(2θ)−4)/(36t)
   is nondecreasing along the stated phase equation. Starting at action
   max(1/2, left action) costs at most 1/2, even after a turning point.
   The remaining phase loss is at most 7/18. This gives C₀ = 3/2 from
   the interior-zero inequality, allowing terminal equality. An empty
   retained interval costs at most 1/2 in action. Phase.flat checks
   integer rounding for constant potentials. Derivation of the ODE,
   identification of action, Sturm oscillation and form inclusion are open.
2. **Dividend.affineSurplus**. On [η,1−η], with continuous density A on
   [0,1] in 1±η², the integrated excess over the action is at least
   (1−2η)(1/2−ε)−2/(Xη) given the shifted ceiling lower bound.
   The reciprocal-speed losses telescope at integer crossings. Tangent
   bounds are integrated directly from the square root. Dividend.quarter
   takes η = ε = 1/64, X ≥ 1024, and outside contribution ≥ −9/128.
   The Neumann crossing law, outside estimate and separation remain open.
3. **Thin.annulus** constructs the two real parameters and checks both
   circle inequalities after clearing the inverse automorphism denominator.
   **Thin.stripHeight** gives H ≤ 4h(1−a) for h ≤ 1/8. **Thin.distortion** bounds
   first and second directional derivatives of log scale by 5/(1−a) and
   28/(1−a)² when both direction components have modulus at most one.
   **Thin.minorant** gives a single affine lower comparison on a cell
   of coordinate radius L ≤ (1−a)/20 with error ≤ 312(L/(1−a))².
   Summed geometric budgets and conformal energy transport remain open.
4. **Miller.ofSectors** constructs DiskLaw, the input to Miller.readSound
   and Miller.through300, from the top inequalities, recurrence, sector
   decomposition and local interlacing. The identity includes the radial
   1+z₁, angular multiplicity two, and an exact terminal correction.
   Accepted comparisons still use Clear. No assertion resolves unaccepted
   thresholds. Spectral completeness and the Bessel hypotheses remain open.
5. **Thin.smallerBox** uses C ≤ h₀Y⁴ and 48BC³ < 5cY for h₀ ≤ 1/2.
   A violation forces 2k < CY¹⁸. This still requires Thin.Inputs.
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
