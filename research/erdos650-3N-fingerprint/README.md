# Erdős #650 free variant: open length-3N windows, AP fingerprints

Repo: Svyable/unsolved-math-lab, branch
research/erdos650-3N-ap-fingerprint-20261212.
Pinned Lean 4.36.0, core only, no Mathlib.

**Scope.** The original length-2N problem #650 is ALREADY SOLVED by
van Doorn, Li and Tang, 2026 (arXiv:2603.28636), with a Lean proof.
This module instead attacks the distinct **length-3N** matching
variant, including its unresolved 9-element threshold. The work
claims novel local Lean definitions/bridges, NOT a novel resolution
of the original problem, and NOT an unconditional f_3(9)=9 proof.

## Arithmetic-to-combinatorial bridge

Window.lean defines an exact open integer-start interval
x<b<x+3N, a valid divisor-neighbor relation, the canonical
kth multiple after x, and a full neighborhood-cover predicate.

Unconditionally for every 0<a<N, the canonical first THREE
consecutive multiples are inside the open window. For a=N,
the first TWO are always inside; the THIRD is inside if and
only if x%N>0 (so it is excluded exactly when N|x).
This isolates the one potentially degree-two denominator.

Fingerprint.lean defines a computable AP difference fingerprint
from a proposed list of neighbor integers B:

    a is supported iff B contains some t,t+a,t+2a.

Any genuine COVER of all divisor neighbors of distinct A
with 0<a<N forces at least |A| different AP steps.
The theorem nine_small_denominators_force_nine_targets
makes the exact conditional implication explicit:
if every eight-point set supports at most eight AP steps,
nine distinct small denominators cannot share only eight
divisor-neighbor integers.

The theorem nine_full_denominators_nonboundary also handles
all 0<a<=N when x%N>0, eliminating the nonexceptional
boundary case, under the same combinatorial assumption.

## New candidate flip lemma and independent falsifiers

EightPointAPRigidity N is a PURE combinatorial conjecture:
any eight distinct integer points support at most eight
positive three-term AP differences below N.
This is NOT proved for all N, and must be independently
verified before it can be used as an unconditional result.

The explicit 8-point set

    {0,2,4,5,8,9,10,16}

supports ALL eight differences 1,2,3,4,5,6,7,8. Lean
certifies it and refutes any stronger proposed universal
bound of seven. The very same set does NOT fully cover the
divisor-neighbors for A={1,...,8} in a 3N window: an AP
fingerprint is only a NECESSARY test, not a sufficient
arithmetic/graph model.

An independent finite Python enumeration of 170,544
translated 8-point sets inside [0,22] found a maximum of
eight supported steps, but **this bounded enumeration
proves no unbounded statement**. The standalone Lean
numerical witness and the general bridge are kernel checked.

## Remaining exact wall

To prove the global f_3(9)=9 variant via this route requires:

1. Prove EightPointAPRigidity uniformly for all finite
   integer sets B, or replace it by a correct arithmetic
   restriction on B and the canonical window.
2. Handle the exceptional case a=N and N|x where the
   third multiple lies on the open right endpoint.
3. Connect any integer-start proof to the exact
   real-start formulation and to the full matching/Hall
   quantifiers, including all smaller subsets.
4. Independently verify prior art, licenses, and
   the mathematical novelty of any newly established
   global claim before upstream contribution.

None of these missing statements is assumed in a theorem
purporting to solve f3(9). No original 2N theorem is rebranded.

## Reproduce

    bash research/erdos650-3N-fingerprint/check.sh
    python3 research/erdos650-3N-fingerprint/replay.py

Lean 4.36.0, warnings as errors, no sorry/admit/custom axioms.
#print axioms shows only standard propext, Classical.choice,
Quot.sound. Python replay runs exact integer arithmetic, tests
the endpoint exception, verifies genuine neighborhoods, the
sharp eight-point witness and a bounded exhaustive search.
Python -O is rejected.
