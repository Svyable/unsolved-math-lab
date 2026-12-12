# Exact ten-point Hall transport

This lane continues #109 at `0cb0945ed538bfffbc2b3cc6662be0b7b6958eb7`.
The source is in `HallTransport.lean`; the arithmetic core is imported from
`TenCore.lean`. The complete transport and equality wrapper have passed a local Lean 4.33.1
replay with warnings treated as errors and all six named declarations using
only standard axioms. The source hash and exact output are recorded below.
Remote CI is a separate exact-head check; the old core-only green receipt
does not certify this file.

## Exact statements

- `Erdos650Ten.Transport.hall_ten`: every actual set of at most ten positive
  strides bounded by N has at least its own cardinality of neighboring
  multiples in the real open interval (x,x+3N), for every real x >= 1.
- `Erdos650Ten.Transport.matching_ten`: Hall supplies an injective choice
  of one multiple per stride in that same window.
- `Erdos650.fScale_three_small`: fScale 3 m = m for every natural m <= 10.
- `Erdos650.fScale_three_ten`: fScale 3 10 = 10.

The HasMatching/fScale definitions match the same-repository #99 interface
at `4911121d8841980d9af4215ecae12a4990db9c3b`. The equality wrapper proves
the upper bound from injectivity and the lower bound from matching_ten.
No result for eleven or more strides, historical novelty, original 2N
ownership, or external registration is claimed.

## Crossed hypotheses

For each Hall subset, the two consecutive-multiple crossing maps have
injective gap labels. The first maps into L x M; the second into M x R
after removing at most the single stride N. Their separate cardinal bounds
force the unique deficient profile (2,5,2). Exact image-card equality makes
the first map onto, so every geometric pair supplies an actual divisor
and its divisible left endpoint.

Saturation also handles the open right endpoint: a next multiple at x+3N
would force its middle mark to x+2N and its stride to N, while pairing the
smaller left mark with that same middle mark would require a stride > N.
Thus all successor marks are strictly inside the window. The two
successors of the largest middle mark exhaust the two right marks.
Backward induction through the saturated column forces doubling.
Divisibility then supplies the intermediate third multiple, which lies
between consecutive middle marks and contradicts closure.

The real-coordinate proof does not assume x integral or use an abstract
SAT realization. Hall is applied to every subset, including the empty
set. The sole potentially lost second-cut stride is N.

## Evidence and controls

Pinned replay: Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
The workflow compiles TenCore to an imported object, then HallTransport
with warnings treated as errors, checks all six named transport/equality
axiom reports, and runs the exact checker normally and with Python -O.
Only propext, Classical.choice and Quot.sound are allowed.

The existing core retains the geometric closure falsifier: the nine
marks 10,11,12,13,15,19,27,43,44 satisfy the selected doubling successors
but omit the indispensable intermediate multiple 14. The strict endpoint
control checks that the last multiple at the right edge is excluded.
No finite Python run substitutes for the universal Lean declaration.

## Remaining scope

The target above is complete only when its exact-head compiler and axiom
audit pass. The profile claims for 11--13 in #103 remain a separate lane:
UNSAT reports without a trusted derivation and transport do not cross
this proof boundary.

## Local replay receipt

- Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- `lean -DwarningAsError=true -o HallTransport.olean HallTransport.lean`: exit 0.
- Exact HallTransport source SHA-256: `f427affff8f8a87e94d87499e92e97b8336a4f308ef9249d22c6450900dc6ede`.
- Imported TenCore source matches Git blob `04d3e0ab55d0a7b86d0d12927acaf94419cffcaf`.
- Six named reports are in `hall-replay-4.33.1.log`; every transitive
  axiom set is contained in {propext, Classical.choice, Quot.sound}.
- Actual compiler repairs: natural-number binders on the three carrier
  filters; unfold the crossing pair projection before cast arithmetic;
  remove an already-solved tactic and an unnecessary simplification.
  The theorem statements and mathematical hypotheses were unchanged.
- Aggregate tactic imports were replaced by the four tactics used by
  this proof. The workflow uses the same pinned libraries and import set.

Independent mathematical review checked the open endpoints, the possible
N-stride omission, all Hall subsets, and the empty-set boundary. It found
no mathematical gap. This review is distinct from the compiler receipt.
