#!/usr/bin/env python3
"""Backward Method 7 — SINGER SURGERY: price the atoms.

The blind annealer cannot reach sqrt(N) from a greedy start (greedy
sets are maximal and far below sqrt(N); the only near-full sets are
algebraic). So price the atoms the other way: start from the best
known set — the Singer-native set A, |A| ~ sqrt(N), holes small,
windows uniform — and INSTALL the two endpoint atoms (renewal counts
w ~ N^{1/4}/sqrt(2) per end, minimal greedy rulers in strips of width
S = 3 w^2):

  1. Clear the strips [1, S] and [N-S+1, N] of Singer points.
  2. The atoms' difference set D = Delta(L) u Delta(R) has
     |D| ~ sqrt(N)/2 values, and their cross differences against the
     Singer set collide with Singer's own differences all over [1, N].
     Installing the atoms requires breaking every repeated
     difference; install_atoms does this greedily, removing the A1
     point occurring in the most repeated differences until the union
     is Sidon (a greedy installation cost — an upper bound on the true
     minimum damage).
  3. Install L, R. Refill greedily + anneal (fixed atoms) toward the
     Singer size |A|.
  4. CONTROL: remove the same number of points at RANDOM positions
     from A, refill identically. If the control recovers to ~|A| but
     the surgery does not, the shortfall is the atoms' cost — the
     forcing mechanism, quantified as a size shortfall sigma*sqrt(N).

Exactness: every Sidon verdict is exact integer arithmetic; the final
sets are re-verified by brute force. The vertex cover is a greedy
approximation (an upper bound on the true installation cost — the
real cost is <= |C|; the refill shortfall is what is measured).
"""

import json
import math
import os
import random
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import middle_multiscale as mm
from middle_fill_forcing import AnnealState, anneal, measure, GAMMA_FLOOR


def install_lower_bound(A1, atoms):
    """Exact covering lower bound on the number of A1 points that must
    be removed to install the atoms. Build the pair map of A1 u atoms;
    let R be the set of differences realised by >= 2 pairs. Every
    d in R needs >= 1 removed point among the (<= 4) points of its
    realising pairs (removing a point from one realisation leaves the
    other as the unique one). Hence removals >= |R| / max_v coverage(v),
    where coverage(v) = #{d in R : v occurs in a realising pair of d}.
    Returns (|R|, max_coverage, bound)."""
    from collections import Counter
    S = sorted(set(A1) | set(atoms))
    atomset = set(int(x) for x in atoms)
    pm = {}
    reps = {}  # d -> set of realising pairs
    for j in range(len(S)):
        for i in range(j):
            d = S[j] - S[i]
            if d in pm:
                reps.setdefault(d, set()).add(pm[d])
                reps[d].add((S[i], S[j]))
            else:
                pm[d] = (S[i], S[j])
    R = [d for d, ps in reps.items() if len(ps) >= 2]
    cov = Counter()
    for d in R:
        seen = set()
        for (a, b) in reps[d]:
            if a not in atomset:
                seen.add(a)
            if b not in atomset:
                seen.add(b)
        for v in seen:
            cov[v] += 1
    maxcov = max(cov.values()) if cov else 0
    bound = (len(R) + maxcov - 1) // maxcov if maxcov else 0
    return len(R), maxcov, bound


def install_atoms(A1, atoms):
    """Install the fixed atoms into the Sidon set A1, removing a greedy
    minimal-ish set of A1 points so the union is Sidon. Every repeated
    difference involves at least one A1 point (the atoms alone are
    Sidon); repeatedly remove the A1 point occurring in the most
    repeated differences. Returns (installed_sorted_list, removed)."""
    from collections import Counter
    S = sorted(set(A1) | set(atoms))
    atomset = set(int(x) for x in atoms)
    removed = []
    while True:
        pm = {}
        bad = {}
        for j in range(len(S)):
            for i in range(j):
                d = S[j] - S[i]
                if d in pm:
                    bad.setdefault(d, set()).add(pm[d])
                    bad[d].add((S[i], S[j]))
                else:
                    pm[d] = (S[i], S[j])
        if not bad:
            return S, removed
        cnt = Counter()
        for pairs in bad.values():
            for (a, b) in pairs:
                if a not in atomset:
                    cnt[a] += 1
                if b not in atomset:
                    cnt[b] += 1
        if not cnt:
            raise RuntimeError("repeated diff with no A1 point involved")
        v, _ = cnt.most_common(1)[0]
        S.remove(v)
        removed.append(v)


def refill(N, seed_pts, fixed_pts, Mw, target, steps, rng):
    """Greedy top-up over the whole [1, N] except the atom strips is
    NOT used: refill must keep the strips clean, so top-up + anneal
    are restricted by the fixed atoms only in the sense that atoms are
    never dropped; adds anywhere are allowed (the strips are already
    Sidon-blocked by the atoms' dense differences in practice).
    Returns the annealed point list."""
    st = AnnealState(N, seed_pts, fixed_pts, Mw)
    _, best = anneal(st, target, steps, rng, lam_short=5.0, nu_hole=1.0)
    return sorted(int(x) for x in best)


def surgery_N(N, steps=30000, seed=0):
    rng = random.Random(seed)
    w = int(round(N ** 0.25 / math.sqrt(2.0)))
    L, R, S = mm.build_endpoints(N, w)
    lo, hi = 2 * S, N - 2 * S
    Mw = int(round(math.sqrt(2.0) * N ** 0.75))
    hs = []
    h = 2 * int(math.ceil(math.sqrt(N)))
    while h < N ** 0.75:
        hs.append(h)
        h *= 2
    # Singer-native base set
    Mn, ninfo = mm.family_singer_native(N, L, R, lo, hi, 0, w)
    A = sorted(ninfo["native_L"] + ninfo["native_R"] + Mn)
    singer_size = len(A)
    print(f"N={N} w={w} S={S} singer_size={singer_size} Mw={Mw}",
          flush=True)
    res = {"N": N, "w": w, "S": S, "singer_size": singer_size, "Mw": Mw}

    # --- surgery ---
    cleared = [x for x in A if x <= S or x > N - S]
    A1 = [x for x in A if x not in set(cleared)]
    D = mm.diff_set(L) | mm.diff_set(R)
    nR, maxcov, lb = install_lower_bound(A1, sorted(L + R))
    A2, removed = install_atoms(A1, sorted(L + R))
    ok, bad = mm.check_sidon(A2)
    assert ok, f"surgery set not Sidon, repeated {bad}"
    print(f"  surgery: cleared_strips={len(cleared)} "
          f"|D|={len(D)} repeated_diffs={nR} max_coverage={maxcov} "
          f"LOWER_BOUND_removals={lb} ({lb / math.sqrt(N):.3f}/sqrtN) "
          f"greedy_removed={len(removed)} ({len(removed) / math.sqrt(N):.3f}/sqrtN) "
          f"size_after_install={len(A2)} "
          f"deficit_vs_singer={(singer_size - len(A2)) / math.sqrt(N):.3f}/sqrtN",
          flush=True)
    res["surgery_install"] = {"cleared": len(cleared), "|D|": len(D),
                              "repeated_diffs": nR, "max_coverage": maxcov,
                              "lower_bound_removals": lb,
                              "lower_bound_per_sqrtN": lb / math.sqrt(N),
                              "greedy_removed": len(removed),
                              "greedy_per_sqrtN": len(removed) / math.sqrt(N),
                              "size_after_install": len(A2)}
    t0 = time.time()
    A3 = refill(N, A2, sorted(L + R), Mw, singer_size, steps, rng)
    meas = measure(N, A3, L, R, Mw, hs)
    meas["seconds"] = time.time() - t0
    res["surgery"] = meas
    print(f"  [surgery+refill] |A|={meas['size']} "
          f"shortfall_vs_singer={(singer_size - meas['size']) / math.sqrt(N):.3f}/sqrtN "
          f"delta={meas['delta_bad_window']:.3f} "
          f"gap/Mw={meas['largest_gap_over_Mw']:.3f} "
          f"holes_max={meas['holes'][str(max(hs))]['holes_per_sqrtN']:.2f}/sqrtN "
          f"Dcost={meas['D_defect_cost']:.3f} ({meas['seconds']:.0f}s)", flush=True)

    # --- control: remove the same count at random, refill identically ---
    n_remove = len(cleared) + len(removed)
    victims = rng.sample(sorted(A), n_remove)
    B2 = sorted(set(A) - set(victims))
    ok, bad = mm.check_sidon(B2)
    assert ok
    t0 = time.time()
    B3 = refill(N, B2, [], Mw, singer_size, steps, rng)
    meas_c = measure(N, B3, [], [], Mw, hs)
    meas_c["seconds"] = time.time() - t0
    res["control"] = meas_c
    print(f"  [control+refill] |A|={meas_c['size']} "
          f"shortfall_vs_singer={(singer_size - meas_c['size']) / math.sqrt(N):.3f}/sqrtN "
          f"delta={meas_c['delta_bad_window']:.3f} "
          f"gap/Mw={meas_c['largest_gap_over_Mw']:.3f} "
          f"holes_max={meas_c['holes'][str(max(hs))]['holes_per_sqrtN']:.2f}/sqrtN "
          f"Dcost={meas_c['D_defect_cost']:.3f} ({meas_c['seconds']:.0f}s)",
          flush=True)
    res["atoms_cost_per_sqrtN"] = (meas_c["size"] - meas["size"]) / math.sqrt(N)
    print(f"  ATOMS COST = {res['atoms_cost_per_sqrtN']:.3f} sqrt(N) "
          f"({res['atoms_cost_per_sqrtN'] * math.sqrt(N):.0f} points)",
          flush=True)
    return res


def main():
    Ns = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 \
        else [10000, 65536]
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 30000
    out = sys.argv[3] if len(sys.argv) > 3 else "surgery_results.json"
    allres = []
    for N in Ns:
        allres.append(surgery_N(N, steps=steps, seed=777))
        with open(out, "w") as f:
            json.dump(allres, f, indent=1)
        print(f"  wrote {out}", flush=True)
    print("DONE")


if __name__ == "__main__":
    main()
