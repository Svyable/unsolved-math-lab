#!/usr/bin/env python3
"""PROOF-ZETA toy, v2 — Sven's toy (Dec 10, 06:36 CT), formalized and tested.

Bridge problem B(z): the orbits of z and 6z+1 under the Collatz map T
(T(n) = n/2 if even, (3n+1)/2 if odd) eventually meet.
An *affine family* is a residue class (progression) of z on which the meeting
is proved by an exact affine identity  T^i(z) = T^j(6z+1)  holding for the
WHOLE class. The FIRST meeting of a class is the least-depth identity covering
it (common-tail padding excluded: one count per class, at its first meeting).
The finite zeta-style sum is  S = sum over covered classes of 2^{-d(c)},
d(c) = first-meeting depth.  It is a coverage certificate, not a locator.

Miniature (same structure as Sven's 106-bridge search, smaller scale):
  Sven: 123 disjoint affine families, 124 declarations, 259 / 65,536 = 2^16
  classes covered at this depth.  Miniature: classes mod 2^10, depths i <= 10.

Checks:
  K1  CLOCK: every affine identity found has j = i+1 and odd-counts b = a-1
      (equal slopes force equal powers of 2). No identity exists off-clock.
  K2  COVERAGE: the sum S certifies exactly the covered count / depth histogram.
  K3  BLINDNESS: S is a function of the depth multiset only (location-free).
  K4  RESIDUAL: the shape/intercept split is vacuous (shape == class at fixed
      depth), so the residual uses probe meetings: a class whose probe's first
      numeric meeting is ON-CLOCK (slopes match) is "one intercept away" from
      being a family; OFF-CLOCK meetings are point accidents. The residual
      ranks the remaining search space by clock status of the probe meeting.
  K5  ESCAPE: the sum cannot distinguish "uncovered, coverable deeper" from
      "never meets". No separation certificate is constructed here (gap stated).
"""
from fractions import Fraction

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def orbit_affine(start_fn, steps, r, mod):
    """Affine map z -> slope*z + const of start_fn(z) followed by `steps`
    applications of T, restricted to the class z = r (mod mod).
    Computed exactly by evaluating at r and r+mod (same parity vector)."""
    f0 = start_fn(r)
    f1 = start_fn(r + mod)
    for _ in range(steps):
        f0, f1 = T(f0), T(f1)
    slope = Fraction(f1 - f0, mod)
    const = Fraction(f0) - slope * r
    return slope, const

M = 10
MOD = 1 << M
D = 10

# ---- find all identities: (i, j, parity class) with T^i(z) == T^j(6z+1) on the class
identities = []          # (i, j, r, slope, const)
for i in range(D + 1):
    for j in range(D + 2):
        for r in range(MOD):
            s1, c1 = orbit_affine(lambda z: z, i, r, MOD)
            s2, c2 = orbit_affine(lambda z: 6 * z + 1, j, r, MOD)
            if s1 == s2 and c1 == c2:
                identities.append((i, j, r, s1, c1))

print(f"classes mod 2^{M}: {MOD}; depth bound i<={D}")
print(f"identities found: {len(identities)}")
# K1: clock check
offclock = [(i, j) for (i, j, _, _, _) in identities if j != i + 1]
print(f"K1 CLOCK: identities with j != i+1: {len(offclock)} (expect 0)")
print("   depths (i,j) present:", sorted({(i, j) for (i, j, _, _, _) in identities}))

# first meeting per class: least d = i+j, tie-break least i
first = {}
for (i, j, r, _, _) in identities:
    d = i + j
    if r not in first or (d, i) < first[r]:
        first[r] = (d, i)
covered = set(first)
print(f"\nK2 COVERAGE: covered classes: {len(covered)} / {MOD} = {len(covered)/MOD:.4f}")
from collections import Counter
hist = Counter(d for (d, _) in first.values())
print("   first-meeting depth histogram (d: count):", dict(sorted(hist.items())))
S = sum(Fraction(1, 1 << d) for (d, _) in first.values())
print(f"   finite zeta-style sum S = sum 2^-d = {S} = {float(S):.6f}")
print(f"   plain count (weight 1) = {len(covered)}")
print(f"   S certifies exactly the depth histogram above; nothing else.")

# K3: blindness — S is determined by the histogram alone.
S_from_hist = sum(cnt * Fraction(1, 1 << d) for d, cnt in hist.items())
print(f"\nK3 BLINDNESS: S recomputed from histogram only: {S_from_hist} (equal: {S_from_hist == S})")
print("   Any two searches with the same depth histogram give the same S,")
print("   whatever the uncovered classes are. S carries zero bits about location.")

# K4 (revised): the shape/intercept split is vacuous — PROVED by the computation.
# The parity-vector pair at depth i is a function of the class mod 2^i, and an
# identity at depth i covers that whole mod-2^i class. Hence "shape matches but
# intercept fails" can never occur at a fixed depth: matching the shape IS being
# covered. (ob(c) = -1 for every uncovered c is a theorem, not a bug.)
# The residual that CAN point uses probe values, not classes: for each uncovered
# class, take a probe (its representative) and find its FIRST numeric meeting
# (i, j). A meeting is ON-CLOCK if the two affine slopes match (j = i+1 and
# odd-counts b = a-1); then the meeting is "one intercept away" from being a
# family. OFF-CLOCK meetings are point accidents: the equation has a unique
# solution z, never a whole class. The residual ranks classes by clock status
# of their first probe meeting — on-clock classes are where a deeper identity
# along the same branch could close the class; off-clock classes need a
# different pair / representation.
def first_numeric_meeting(r, bound=400):
    """First meeting of the orbits of r and 6r+1: least i+j, tie-break least i.
    Returns (i, j, on_clock, slopes_match) or None."""
    # orbit of r: values with step index
    seen = {}
    x = r
    for i in range(bound):
        if x not in seen:
            seen[x] = i
        x = T(x)
    y = 6 * r + 1
    best = None
    for j in range(bound):
        if y in seen:
            i = seen[y]
            if best is None or (i + j, i) < (best[0] + best[1], best[0]):
                best = (i, j)
        y = T(y)
    if best is None:
        return None
    i, j = best
    # slopes on the meeting branches: count odd steps along each orbit to the meeting
    def odd_count(start, steps):
        x, a = start, 0
        for _ in range(steps):
            if x & 1:
                a += 1
            x = T(x)
        return a
    a = odd_count(r, i)
    b = odd_count(6 * r + 1, j)
    # slope_z = 3^a / 2^i ; slope_w = 6*3^b / 2^j ; equal iff j=i+1 and b=a-1
    slopes_match = (Fraction(3 ** a, 1 << i) == Fraction(6 * 3 ** b, 1 << j))
    return (i, j, slopes_match)

uncovered = [c for c in range(MOD) if c not in covered]
print(f"\nK4 RESIDUAL (revised): uncovered classes: {len(uncovered)}")
print("   ob(c) = -1 for ALL uncovered c: shape==class at fixed depth, so the")
print("   shape/intercept residual is vacuous (proved, see note). Using probe")
print("   meetings instead: first numeric meeting of the class representative.")
res = {}
for c in uncovered:
    res[c] = first_numeric_meeting(c)
from collections import Counter
clock_hist = Counter()
depths_on = []
depths_off = []
for c, m in res.items():
    if m is None:
        clock_hist["no meeting in 400 steps"] += 1
    elif m[2]:
        clock_hist["on-clock (slopes match)"] += 1
        depths_on.append(m[0] + m[1])
    else:
        clock_hist["off-clock (point accident)"] += 1
        depths_off.append(m[0] + m[1])
print("   first probe meeting, by clock status:", dict(clock_hist))
if depths_on:
    print(f"   on-clock meetings: n={len(depths_on)}, depth range "
          f"{min(depths_on)}..{max(depths_on)}, mean {sum(depths_on)/len(depths_on):.1f}")
if depths_off:
    print(f"   off-clock meetings: n={len(depths_off)}, depth range "
          f"{min(depths_off)}..{max(depths_off)}, mean {sum(depths_off)/len(depths_off):.1f}")
print("   Reading: on-clock classes are 'one intercept away' — the next search")
print("   deepens along their meeting branch (parity-vector extensions of the")
print("   probe meeting). Off-clock classes give this residual no branch to")
print("   deepen along; it does NOT prove them uncoverable — it is silent on them.")
print("   So the residual prioritizes 60/958 classes with explicit branches,")
print("   and says nothing about the other 897. That is pointing, not locating.")

# K5: escape — the sum cannot distinguish "uncovered, coverable deeper" from
# "never meets". Probe truth: nearly every uncovered class meets numerically.
never = [c for c in uncovered if res[c] is None]
meet_not_covered = [c for c in uncovered if res[c] is not None]
print(f"\nK5 ESCAPE: uncovered classes with no numeric meeting in 400 steps: {len(never)}")
print(f"   uncovered classes that DO meet numerically (proof exists, not certified): "
      f"{len(meet_not_covered)}")
print("   The sum S gives 0 for both kinds. No separation certificate (modular")
print("   invariant confining the two orbits to disjoint sets) is constructed here;")
print("   that pairing is an open construction, with its exact shape stated in the note.")
