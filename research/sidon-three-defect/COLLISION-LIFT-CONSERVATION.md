# Collision-lift conservation and localization

2026-12-10 Chicago. Finite definitions and Lean proof source. This module formalizes the distinction exposed by the Fang stress controls (FANG-STRESS-AND-COLLISION-LIFT.md). It does not claim a uniform improvement to Erdős #30.

For each nonnegative integer multiplicity r, hole(r)=1-r and excess(r)=r-1 with natural-number truncated subtraction. For a finite list of multiplicities, the total multiplicity plus hole mass equals the number of bins plus excess mass. In particular an averaged cap can hide positive excess by cancelling holes, while zero excess plus exact saturation forces each bin to be occupied exactly once.

For weighted bins (w,r), define weightedMass=sum w*r, weight=sum w, weightedHoles=sum w*hole(r), weightedExcess=sum w*excess(r). The exact conservation relation is weightedMass+weightedHoles=weight+weightedExcess. Weighted excess vanishes iff every positively weighted bin has multiplicity at most one.

Main bridge: lifted_localization. Suppose every selected weight w>=m, weight<=weightedMass+D, and weightedExcess<=C. Then

    m * holes (xs.map Prod.snd) <= D+C.

This is valid for arbitrary natural multiplicities, without a Sidon assumption. It transfers any independently established weighted collision budget and weighted energy deficit to actual missing-distance mass. For a genuinely Sidon histogram C=0; for relaxed profiles, the C hypothesis must be supplied and cannot be inferred from an averaged cap. The result controls a finite selected list of bins, with nonnegative integer weights; rational weights can be scaled by a common denominator in applications but the rational/analytic scaling is not formalized here.

The module contains twelve named declarations. The first run (48702995282) failed at weighted_holes_lower: omega treated a tuple projection as an independent expression. The correction at 035061c12b457425b7b5be231f8ecb12043afc0b uses explicitly typed multiplication monotonicity and Nat.add_le_add. The pinned replay/build/axiom workflow is .github/workflows/sidon-fang-stress.yml, corrected run 48703137163.

Remaining target: produce a strictly positive deficit lower bound in the genuine saturated profile class, then connect to inverse completeness. This finite conservation theorem is only an interface; it supplies no such positive lower bound. No changes to Collatz.
