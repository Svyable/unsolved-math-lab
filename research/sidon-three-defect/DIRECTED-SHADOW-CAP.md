# Symmetric shadows for cyclic Sidon insertion

The directed shadow at a vacant center x is H intersect (x − D), where H
is the set of missing nonzero differences. Count both directions. The
additional reflected shadow has the same size; the two shadows intersect
in at most two residues by uniqueness of old sums. At two different
centers the symmetric shadows meet in at most six residues: the two
same-direction intersections have size at most one each by difference
uniqueness, and the two crossed ones have size at most two each by sum
uniqueness.

Let e = |H|, let s be the number of centers being tested, and suppose
each forward shadow has size at least u. Put l = max(2u − 2, 0).
The Lean theorem `SidonDirectedShadow.symmetric_finite_cap` gives
`s(l² − 6e) ≤ e(l − 6)` for a nonempty collection of such centers.
This is an incidence double count; the solver is not in the trust base.

The Lean theorem `forward_repair_coverage` supplies u = m − 4d for sites
repairable with d deletions, and `finite_repair_cap` combines both steps. Thus if e/m → c and
d = o(m), there are at most floor(c/2) such sites eventually.
The factor two is sharp at c = 2r: remove r fixed marks from perfect
cyclic difference sets of growing size; every removed mark can be
reinserted alone. The asymptotic inference and sharpness construction
are written, not dependencies of the Lean endpoint. This does not
transfer to arbitrary linear Sidon sets or change the Erdős #30 coefficient.

## Replay

With Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and Lean 4.33.1,
build the local modules in order with this directory on LEAN_PATH:
SidonDirectedShadow, SidonOverlapCap, SidonSymmetricCap, SidonConcreteRepair.
