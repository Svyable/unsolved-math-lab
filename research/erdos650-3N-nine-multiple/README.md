# Erdős #650 — open 3N-window variant: degree / intersection bridge

Repository: Svyable/unsolved-math-lab.
Base: 57737573a0bce65c5c57ab410da3de619c65f187.
Branch: research/erdos650-3N-nine-multiple-20261212.

The original 2N problem is solved externally. This module does not
claim to solve the open 3N variant or the exact global f₃(9).

## Main unconditional finite theorem

The source defines actual complete divisor-neighborhood covers
for an integer lower endpoint x and an open interval (x,x+3N).
For every positive denominator a with 9a<3N,
the canonical multiples a,2a,...,9a (shifted to follow x)
are nine distinct integer neighbors in the SAME window.
A complete cover B therefore has |B|≥9.

Consequently an eight-neighbor cover must satisfy
3N≤9a for EVERY denominator a in A. This is a genuine
arithmetic restriction absent from the coarse 3AP fingerprint.

The inequality is SHARP for a single denominator at equality.
For all a>0, N=3a and x=0, the entire divisor neighborhood
of a is exactly {a,2a,...,8a}, a list of eight points.
This family is certified in Lean: no silent strict/weak
open-endpoint convention switch is permitted.

## Novel two-denominator bridge

If two denominators a,b are present, with 8a<3N,
2b<3N and a∤b, then the first eight a-multiples are
distinct and one of the first two consecutive b-multiples
cannot be divisible by a. Thus all actual neighborhoods
contain at least NINE distinct vertices. Lean certifies
incompatible_companion_nine_degree for all positive a,b,
all N and all integer starting endpoints x.

## Unconditional finite Hall-neighborhood result

For every integer N≤12, every integer start x, every
Nodup nine-element list A of positive denominators ≤N,
and every B containing ALL their open-3N divisor neighbors:

    9 ≤ B.length.

For N≤11, the single-denominator lower bound suffices:
at most eight eligible denominators can satisfy 3N≤9a.
At N=12 the only nine-element candidate set after this
restriction is A={4,...,12}. It contains 4 and 5, and
the new 8a+2b incompatible-companion argument yields nine
neighbors unconditionally.

This is a genuine infinite-in-x, finite-in-N theorem,
not just finite computation. It is not the original
f₃(9)=9, which quantifies over arbitrarily large N
and potentially REAL interval starts.

## Independent finite exhaustive CRT audit

replay.cpp tests every residue x modulo lcm(1,...,12)=27720,
and every nine-element subset A⊆{1,...,N} for N=9..12,
using exact 64-bit bitsets of ALL open-window integer multiples
of each denominator. It checks 7,927,920 endpoint/subset pairs.
The observed minimal neighborhood cardinalities are:

N=9: 26, N=10: 21, N=11: 19, N=12: 18.

These stronger small-case numerical minima are only
independently computed, NOT Lean theorems in this module.
No inference is drawn from this finite residue period
for unbounded N.

## Next exact wall

For N≥13, the single-denominator count leaves wider sets,
and two-denominator overlap/factor resonance must be controlled
in more general nine-element configurations. The previously
introduced EightPointAPRigidity remains UNPROVED, and
an AP fingerprint is only a NECESSARY condition for a real
divisibility neighborhood. An improved route should combine
actual arithmetic neighbor counts, gcd/lcm overlaps, and
Hall subset quantifiers rather than pretending arbitrary
AP-difference data are sufficient.

## Verification

    bash research/erdos650-3N-nine-multiple/check.sh
    c++ -std=c++17 -O3 -Wall -Wextra -Werror research/erdos650-3N-nine-multiple/replay.cpp -o /tmp/erdos650-nine-check
    /tmp/erdos650-nine-check

Lean 4.36.0, -DwarningAsError=true, no sorry/admit/custom axioms,
#print axioms restricted to propext, Classical.choice, Quot.sound.
Exact-head CI includes both the clean Lean build and full CRT audit.
