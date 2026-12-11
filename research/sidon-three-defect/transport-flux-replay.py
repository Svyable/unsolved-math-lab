#!/usr/bin/env python3
"""Exact replay: the 1D transport identity  W_1(eta+, eta-) = sum_t |J(t)|.

Setting (cyclic, matched cardinality).  Fix v odd and a linear Sidon set
B subset [0, v-1] with m = |B|.  For 1 <= d <= (v-1)/2 put

    r_B(d) = 1_{d in B-B} + 1_{v-d in B-B}   in {0, 1, 2},
    eta(d) = r_B(d) - 1                     in {-1, 0, +1},
    J(t)   = sum_{j<=t} eta(j)              (cumulative defect flux),
    eta+   = positive part of eta (doubled classes / collisions),
    eta-   = negative part of eta (missing classes / holes).

At matched cardinality (|B| = m, v = m(m-1)+1) the counting identity
Z_B - P_B = (v-1)/2 - C(m,2) gives sum eta = 0, so eta+ and eta- have
equal total mass and the earth-mover distance W_1(eta+, eta-) on the line
is defined.  The 1D optimal-transport identity is

    W_1(eta+, eta-) = sum_{t=1}^{T} |J(t)|,   T = (v-1)/2,

because J(t) is the difference of the two cumulative distribution
functions and J(T) = 0.

This script checks the identity EXACTLY (integer arithmetic only) by two
independent computations:

  (A) prefix sums: J(t) from eta, then sum |J(t)|;
  (B) monotone matching: sort the positions of the +1 units and of the -1
      units and pair k-th with k-th (optimal on a line by the Monge
      property); W_1 = sum_k |p_k - q_k|.

It also checks the Abel (summation-by-parts) identity that ties the
window variance to the flux,

    Defect_H(B) := sum_{d<H} (H-d) eta(d) = sum_{t<H} J(t),

for every H, and records the boundary of the W_1 identity: for unmatched
cardinality sum eta = C(m,2) - (v-1)/2 != 0, so J(T) != 0 and the two
masses differ (no balanced transport; the matching form is undefined).

Corpora (all deterministic; fixed RNG seed):
  (1) exhaustive: every Sidon subset of [0, v-1] for odd v = 3..13;
  (2) Singer perfect difference sets (q = 2, 3, 4): eta == 0, W_1 = 0;
  (3) cardinality-preserving single swaps of those Singer sets that stay
      Sidon: non-trivial balanced flux, identity checked;
  (4) random Sidon sets at matched moduli v = 31 (m = 6) and v = 43
      (m = 7), plus unmatched sizes m +/- 1 for the boundary case.

Stdlib only.  Run:  python3 research/sidon-three-defect/transport-flux-replay.py
"""

import random
import sys

CHECKS = {"identity": 0, "abel": 0, "balanced": 0, "unbalanced": 0,
          "zero_flux": 0, "sets": 0}


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def eta_of_set(B, v):
    """eta[d] for d = 1..(v-1)//2, as a 1-based list (index 0 unused)."""
    diffs = set()
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            diffs.add(B[j] - B[i])
    T = (v - 1) // 2
    eta = [0] * (T + 1)
    for d in range(1, T + 1):
        r = (1 if d in diffs else 0) + (1 if (v - d) in diffs else 0)
        eta[d] = r - 1
    return eta


def is_sidon(B):
    seen = set()
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            d = B[j] - B[i]
            if d in seen:
                return False
            seen.add(d)
    return True


def flux(eta):
    """J[t] for t = 0..T, J[0] = 0."""
    J = [0] * len(eta)
    for t in range(1, len(eta)):
        J[t] = J[t - 1] + eta[t]
    return J


def w1_by_flux(eta):
    J = flux(eta)
    return sum(abs(x) for x in J[1:]), J


def w1_by_matching(eta):
    """Monotone matching of +1 positions against -1 positions.

    Returns None when the masses differ (unbalanced: no transport).
    """
    pos = [d for d in range(1, len(eta)) if eta[d] == 1]
    neg = [d for d in range(1, len(eta)) if eta[d] == -1]
    if len(pos) != len(neg):
        return None
    return sum(abs(p - q) for p, q in zip(pos, neg))


def defect_H(eta, H):
    return sum((H - d) * eta[d] for d in range(1, H))


def verify_set(B, v, tag):
    """Check the identities for one Sidon set; count checks."""
    eta = eta_of_set(B, v)
    T = (v - 1) // 2
    m = len(B)
    CHECKS["sets"] += 1
    J = flux(eta)
    # Counting identity: sum eta = C(m,2) - (v-1)/2, i.e. J(T) is that.
    check(J[T] == m * (m - 1) // 2 - T,
          f"{tag}: J(T)={J[T]} != C({m},2)-{T}")
    # Abel identity for every window H.
    for H in range(2, T + 1):
        check(defect_H(eta, H) == sum(J[t] for t in range(1, H)),
              f"{tag}: Abel fails at H={H}")
        CHECKS["abel"] += 1
    if J[T] == 0:
        CHECKS["balanced"] += 1
        w_flux, _ = w1_by_flux(eta)
        w_match = w1_by_matching(eta)
        check(w_match is not None, f"{tag}: balanced but no matching")
        check(w_flux == w_match,
              f"{tag}: W1 flux={w_flux} != matching={w_match}")
        CHECKS["identity"] += 1
        if all(e == 0 for e in eta[1:]):
            CHECKS["zero_flux"] += 1
    else:
        CHECKS["unbalanced"] += 1
        check(w1_by_matching(eta) is None,
              f"{tag}: unbalanced but matching exists")


def exhaustive(max_v=13):
    for v in range(3, max_v + 1, 2):
        for mask in range(1, 1 << v):
            B = [k for k in range(v) if (mask >> k) & 1]
            if is_sidon(B):
                verify_set(B, v, f"exhaustive v={v} B={B}")


def singer_sets():
    # (q, v, D); each D is a perfect difference set mod v: every nonzero
    # residue occurs exactly once as an ordered modular difference.
    # Verified by the assertion below, not assumed.
    return [
        (2, 7, [0, 1, 3]),
        (3, 13, [0, 1, 3, 9]),
        (4, 21, [0, 1, 4, 14, 16]),
    ]


def check_singer_perfect(q, v, D):
    residues = set()
    for a in D:
        for b in D:
            if a != b:
                residues.add((b - a) % v)
    check(residues == set(range(1, v)),
          f"Singer q={q}: D={D} is not perfect mod {v}")
    check(len(D) == q + 1 and v == q * q + q + 1, "Singer parameters")


def singer_and_swaps():
    for q, v, D in singer_sets():
        check_singer_perfect(q, v, D)
        verify_set(sorted(D), v, f"Singer q={q}")
        # Cardinality-preserving single swaps that stay Sidon.
        n_swap = 0
        for out in D:
            for inn in range(v):
                if inn in D:
                    continue
                B = sorted((set(D) - {out}) | {inn})
                if is_sidon(B):
                    verify_set(B, v, f"Singer-swap q={q} B={B}")
                    n_swap += 1
        print(f"  Singer q={q} v={v}: {n_swap} Sidon single-swaps checked")


def random_matched(seed=20261210, trials=400):
    rng = random.Random(seed)
    for m, v in [(6, 31), (7, 43)]:
        check(v == m * (m - 1) + 1, "matched modulus")
        n_bal, n_unbal = 0, 0
        for _ in range(trials):
            # Greedy random Sidon build; keep what we get.
            B, used = [], set()
            order = list(range(v))
            rng.shuffle(order)
            for x in order:
                cand = sorted(B + [x])
                if is_sidon(cand):
                    B, used = cand, used | {x}
                if len(B) >= m + 1:
                    break
            if len(B) < m - 1:
                continue
            B = sorted(B[:m + 1]) if len(B) > m + 1 else sorted(B)
            verify_set(B, v, f"random m={m} B={B}")
            if len(B) == m:
                n_bal += 1
            else:
                n_unbal += 1
        print(f"  random matched m={m} v={v}: {n_bal} balanced, "
              f"{n_unbal} unbalanced (m+/-1) sets checked")


def main():
    print("transport-flux replay: W_1(eta+, eta-) = sum_t |J(t)|")
    print("corpus (1): exhaustive Sidon subsets, odd v = 3..13")
    exhaustive()
    print(f"  after exhaustive: {CHECKS['sets']} sets, "
          f"{CHECKS['identity']} identities, {CHECKS['abel']} Abel checks")
    print("corpus (2)+(3): Singer perfect sets and Sidon single-swaps")
    singer_and_swaps()
    print("corpus (4): random Sidon sets, matched moduli v=31,43")
    random_matched()
    print("CHECKS:", CHECKS)
    check(CHECKS["identity"] == CHECKS["balanced"] and CHECKS["balanced"] > 0,
          "no balanced identity checked")
    check(CHECKS["unbalanced"] > 0, "no unbalanced boundary case exercised")
    check(CHECKS["zero_flux"] >= 3, "Singer zero-flux cases missing")
    print("ALL CHECKS PASSED: W_1 by prefix flux == W_1 by monotone "
          "matching on every balanced Sidon set tested; Abel identity "
          "Defect_H = sum_{t<H} J(t) holds at every window; unbalanced "
          "sets have J(T) = C(m,2) - (v-1)/2 != 0 as required.")


if __name__ == "__main__":
    main()
