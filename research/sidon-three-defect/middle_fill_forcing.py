#!/usr/bin/env python3
"""Backward Method 7 — INVERSE MIDDLE-FILL: force one bad window.

Question (Sven, Dec 10, refined): given the uniform-bulk inverse
(UNIFORM-BULK-INVERSE.md, b6074f8) — a saturating Sidon family must be
uniform in EVERY moving window of width ~M = sqrt(2) N^{3/4}, with the
largest empty interval o(N^{3/4}) — find the FORCING mechanism: force
ONE bad window from the two crowded ends + the short-distance
constraints, or construct a near-full family meeting ALL the necessary
conditions (both endpoint profiles + uniform bulk + near-complete
short-distance coverage).

Method: joint simulated-annealing optimizer over Sidon sets with the
two endpoint atoms FIXED (renewal counts w ~ N^{1/4}/sqrt(2) per end,
minimal greedy rulers), objective = worst M-window deviation + size
shortfall vs the saturating target + full-coverage holes. Controls: the
same optimizer with NO atoms fixed, and the Singer-native family.
If the atoms force a bad window, the minimized deviation delta stays
bounded away from zero as N grows while the controls go to zero; the
defect cost then follows from the uniform-bulk quantitative test
(gap: >= 15 delta^5/2048) and the three-defect identity converts it
to a coefficient drop.

Exactness: every Sidon verdict is exact integer arithmetic (numpy
bool/int masks are used only as exact 0/1 difference masks; floats
appear only in summary ratios). The annealer maintains the exact
difference set under add/drop/swap/relocate; the final set is
re-verified by brute force (mm.check_sidon).

Status: computation + written argument only. No new bound is claimed,
nothing is Lean-checked, nothing is submitted. See
MIDDLE-FILL-FORCING.md for the argument and the verdict.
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

GAMMA_FLOOR = 2.0 * math.sqrt(2.0) / 3.0  # 0.9428090415...
CERT_GAMMA = 0.942837379248193            # Track B certificate


# ------------------------------------------------------------------ annealer

class AnnealState:
    """Exact Sidon set with fixed atoms, incremental window counts and
    incremental full-coverage hole count. All difference logic is exact
    integer arithmetic."""

    def __init__(self, N, seed_pts, fixed_pts, Mw):
        self.N = N
        self.Mw = Mw
        self.pts = np.array(sorted(seed_pts), dtype=np.int64)
        self.fixed = set(int(x) for x in fixed_pts)
        self.used = np.zeros(N + 1, dtype=bool)
        for j in range(len(self.pts)):
            for i in range(j):
                self.used[int(self.pts[j] - self.pts[i])] = True
        self.nwin = (N - 1) // Mw + 1
        self.wcount = np.zeros(self.nwin, dtype=np.int64)
        for x in self.pts:
            self.wcount[(int(x) - 1) // Mw] += 1
        self.qN = N ** 0.25
        self.mu = Mw / math.sqrt(N)          # expected pts per full Mw-window
        # bulk windows: exclude window 0 and 1 (boundary profile region;
        # the uniform-bulk inverse covers windows at scaled distance ->oo)
        # and the last (partial) window.
        self.bulk_idx = [j for j in range(2, self.nwin - 1)]
        self.lim = Mw // 2                    # full-coverage hole horizon
        self.holes_full = int(self.lim - self.used[1:self.lim + 1].sum())
        self.addable = set()
        self.refresh_addable()

    def refresh_addable(self):
        """Recompute the set of points x with can_add(x) true, exactly
        (vectorised over chunks; midpoints excluded via the pair-sum
        set). Called periodically; stale entries are re-checked by
        can_add at proposal time."""
        pts = self.pts
        ptset = set(int(x) for x in pts)
        mids = set()
        for j in range(len(pts)):
            for i in range(j):
                s = int(pts[i]) + int(pts[j])
                if s % 2 == 0:
                    mids.add(s // 2)
        add = set()
        xs = np.array([x for x in range(1, self.N + 1)
                       if x not in ptset and x not in mids], dtype=np.int64)
        for lo in range(0, len(xs), 2000):
            chunk = xs[lo:lo + 2000]
            d = np.abs(chunk[:, None] - pts[None, :])
            ok = ~self.used[d].any(axis=1)
            add.update(int(x) for x in chunk[ok])
        self.addable = add

    # ---- exact Sidon moves ----
    def _diffs(self, x):
        return np.abs(self.pts - x)

    def can_add(self, x):
        if x < 1 or x > self.N:
            return False
        i = int(np.searchsorted(self.pts, x))
        if i < len(self.pts) and int(self.pts[i]) == x:
            return False
        d = self._diffs(x)
        if len(np.unique(d)) != len(d):
            return False  # midpoint: two equal diffs to existing points
        return not self.used[d].any()

    def add_counted(self, x):
        """Add x (must pass can_add); updates holes_full exactly."""
        d = self._diffs(x)
        self.holes_full -= int((d <= self.lim).sum())
        self.used[d] = True
        i = int(np.searchsorted(self.pts, x))
        self.pts = np.insert(self.pts, i, x)
        self.wcount[(x - 1) // self.Mw] += 1

    def remove(self, x):
        x = int(x)
        i = int(np.searchsorted(self.pts, x))
        assert i < len(self.pts) and int(self.pts[i]) == x
        rest = np.delete(self.pts, i)
        d = np.abs(rest - x)
        self.holes_full += int((d <= self.lim).sum())
        self.used[d] = False
        self.pts = rest
        self.wcount[(x - 1) // self.Mw] -= 1

    # ---- objective ----
    def deviation(self):
        """Worst bulk M-window deviation, in N^{1/4} units."""
        dev = 0.0
        for j in self.bulk_idx:
            dev = max(dev, abs(int(self.wcount[j]) - self.mu) / self.qN)
        return dev

    def objective(self, target, lam_short, nu_hole):
        short = max(0.0, target - len(self.pts)) / self.qN
        return self.deviation() + lam_short * short \
            + nu_hole * self.holes_full / math.sqrt(self.N)


def _scan_addable(st, rng, n_chunks=2, chunk=1200):
    """Vectorised scan of a few random chunks of [1, N] for points whose
    differences are all unused. This is only a PROPOSAL filter: a
    midpoint false positive (two equal diffs to existing points) is
    possible here and is rejected exactly by can_add at add time."""
    pts = st.pts
    found = []
    for _ in range(n_chunks):
        lo = rng.randint(1, max(1, st.N - chunk))
        xs = np.arange(lo, min(st.N, lo + chunk) + 1, dtype=np.int64)
        xs = xs[~np.isin(xs, pts)]
        if len(xs) == 0:
            continue
        d = np.abs(xs[:, None] - pts[None, :])
        fresh = ~st.used[d].any(axis=1)
        found.extend(int(x) for x in xs[fresh])
    return found


def anneal(st, target, steps, rng, lam_short=5.0, nu_hole=3.0,
           T0=0.30, T1=0.005, log_every=0):
    """Simulated annealing on the joint objective. Exact Sidon-ness is
    maintained at every step. Moves: add / drop / swap / relocate /
    grow (drop 1, add up to 2 — the growth move a maximal greedy set
    needs). Returns (best_F, best_snapshot_pts)."""
    cur_F = st.objective(target, lam_short, nu_hole)
    best_F, best_pts = cur_F, st.pts.copy()
    nonfixed = [int(x) for x in st.pts if int(x) not in st.fixed]
    addable = sorted(st.addable)
    for step in range(steps):
        T = T0 * (T1 / T0) ** (step / max(1, steps - 1))
        r = rng.random()
        if r < 0.30:
            # add a random addable point (re-checked exactly)
            if not addable:
                continue
            x = rng.choice(addable)
            if not st.can_add(x):
                continue
            st.add_counted(x)
            addable.remove(x)
            new_F = st.objective(target, lam_short, nu_hole)
            if new_F <= cur_F or rng.random() < math.exp(-(new_F - cur_F) / T):
                cur_F = new_F
                nonfixed.append(int(x))
                if new_F < best_F:
                    best_F, best_pts = new_F, st.pts.copy()
            else:
                st.remove(x)
                addable.append(int(x))
        elif r < 0.45:
            # drop a random non-fixed point
            if len(nonfixed) == 0:
                continue
            x = rng.choice(nonfixed)
            st.remove(x)
            new_F = st.objective(target, lam_short, nu_hole)
            if new_F <= cur_F or rng.random() < math.exp(-(new_F - cur_F) / T):
                cur_F = new_F
                nonfixed.remove(x)
                addable.append(int(x))
                if new_F < best_F:
                    best_F, best_pts = new_F, st.pts.copy()
            else:
                st.add_counted(x)
                # nonfixed unchanged
        elif r < 0.65:
            # swap: drop one, add one addable
            if len(nonfixed) == 0 or not addable:
                continue
            x_out = rng.choice(nonfixed)
            st.remove(x_out)
            x_in = rng.choice(addable)
            if not st.can_add(x_in):
                st.add_counted(x_out)
                continue
            st.add_counted(x_in)
            addable.remove(x_in)
            new_F = st.objective(target, lam_short, nu_hole)
            if new_F <= cur_F or rng.random() < math.exp(-(new_F - cur_F) / T):
                cur_F = new_F
                nonfixed.remove(x_out)
                nonfixed.append(int(x_in))
                addable.append(int(x_out))
                if new_F < best_F:
                    best_F, best_pts = new_F, st.pts.copy()
            else:
                st.remove(x_in)
                st.add_counted(x_out)
                addable.append(int(x_in))
        elif r < 0.80:
            # GROW: drop one non-fixed point, then add up to two newly
            # addable points found by chunk scan. This is the move a
            # maximal greedy set needs: a drop frees ~k differences,
            # which can unblock two fresh points.
            if len(nonfixed) == 0:
                continue
            x_out = rng.choice(nonfixed)
            st.remove(x_out)
            cands = _scan_addable(st, rng, n_chunks=2, chunk=1200)
            rng.shuffle(cands)
            added = []
            for cand in cands:
                if len(added) >= 2:
                    break
                if st.can_add(cand):
                    st.add_counted(cand)
                    added.append(int(cand))
            new_F = st.objective(target, lam_short, nu_hole)
            if new_F <= cur_F or rng.random() < math.exp(-(new_F - cur_F) / T):
                cur_F = new_F
                nonfixed.remove(x_out)
                nonfixed.extend(added)
                for a in added:
                    if a in addable:
                        addable.remove(a)
                addable.append(int(x_out))
                addable.extend(c for c in cands if c not in added)
                if new_F < best_F:
                    best_F, best_pts = new_F, st.pts.copy()
            else:
                for a in added:
                    st.remove(a)
                st.add_counted(x_out)
        else:
            # relocate a non-fixed point nearby (local probe)
            if len(nonfixed) == 0:
                continue
            x_out = rng.choice(nonfixed)
            st.remove(x_out)
            x_in = None
            for _ in range(8):
                cand = x_out + rng.randint(-2000, 2001)
                if 1 <= cand <= st.N and st.can_add(cand):
                    x_in = cand
                    break
            if x_in is None:
                st.add_counted(x_out)
                continue
            st.add_counted(x_in)
            new_F = st.objective(target, lam_short, nu_hole)
            if new_F <= cur_F or rng.random() < math.exp(-(new_F - cur_F) / T):
                cur_F = new_F
                nonfixed.remove(x_out)
                nonfixed.append(int(x_in))
                if int(x_in) in addable:
                    addable.remove(int(x_in))
                addable.append(int(x_out))
                if new_F < best_F:
                    best_F, best_pts = new_F, st.pts.copy()
            else:
                st.remove(x_in)
                st.add_counted(x_out)
        if log_every and (step + 1) % log_every == 0:
            print(f"    step {step + 1}/{steps} F={cur_F:.4f} "
                  f"|A|={len(st.pts)} dev={st.deviation():.3f} "
                  f"holes_full={st.holes_full}", flush=True)
    return best_F, best_pts


# ------------------------------------------------------------------ measurements

def measure(N, pts, L, R, Mw, hs):
    """Exact final measurements on a Sidon set (list of ints)."""
    pts = sorted(int(x) for x in pts)
    ok, bad = mm.check_sidon(pts)
    assert ok, f"final set not Sidon, repeated difference {bad}"
    M = [x for x in pts if x not in set(L) and x not in set(R)]
    holes = mm.holes_at_scales(L, R, M, hs, N)
    qN = N ** 0.25
    mu = Mw / math.sqrt(N)
    # partition-window deviation (bulk windows only: j >= 2 excludes the
    # boundary-profile region; the last window is partial)
    nwin = (N - 1) // Mw + 1
    wcount = np.zeros(nwin, dtype=np.int64)
    for x in pts:
        wcount[(x - 1) // Mw] += 1
    dev_part = max(abs(int(wcount[j]) - mu) / qN for j in range(2, nwin - 1))
    dev_part2 = max(abs(int(wcount[j]) - mu) / qN for j in range(3, nwin - 2)) \
        if nwin > 5 else dev_part
    # sliding M-windows, step Mw//4, starts in [2Mw, N-3Mw]
    ind = np.zeros(N + 1, dtype=np.int64)
    ind[np.array(pts, dtype=np.int64)] = 1
    cs = np.concatenate([[0], np.cumsum(ind)])
    dev_slide = 0.0
    step = max(1, Mw // 4)
    for s in range(2 * Mw, N - 3 * Mw + 1, step):
        c = int(cs[s + Mw] - cs[s])
        dev_slide = max(dev_slide, abs(c - mu) / qN)
    # largest empty interval (incl. edges), in units of Mw
    gaps = [pts[0] - 1] + [pts[i + 1] - pts[i] for i in range(len(pts) - 1)] \
        + [N - pts[-1]]
    gamma = max(gaps) / Mw
    # D-defect cost of the strict holes at the largest scale
    H = math.sqrt(2.0) * N ** 0.75
    hmax = max(hs)
    dE = mm.diff_set(L) | mm.diff_set(R)
    dM = mm.diff_set(M)
    dmid = dE | dM
    dcost = 0.0
    for d in range(1, hmax // 2 + 1):
        if d not in dmid:
            dcost += (1.0 / H) * max(0.0, 1.0 - d / H)
    dcost *= qN
    return {
        "size": len(pts), "size_per_sqrtN": len(pts) / math.sqrt(N),
        "size_deficit_per_N14": (math.floor(math.sqrt(N) + GAMMA_FLOOR * qN)
                                  - len(pts)) / qN,
        "holes": {str(h): v for h, v in holes.items()},
        "dev_partition": dev_part, "dev_partition_inner": dev_part2,
        "dev_sliding": dev_slide,
        "delta_bad_window": max(dev_part, dev_slide),
        "largest_gap_over_Mw": gamma,
        "D_defect_cost": dcost,
        "translate_test": mm.translate_test(L, R, M),
    }


def tiling_diagnostic(N, Mpts, s0, D=None):
    """Pair-deficit diagnostic on the middle (replaces the earlier
    j-sum tiling version, whose target intervals were miscalibrated:
    the gaps need not exceed s0 when the atoms are wider than minimal).

    For each scale s, supply(s) = # middle-internal pairs at distance
    <= s; demand(s) = s - |D cap [1, s]| = the values in [1, s] the
    middle must realise for near-complete short coverage (the atoms
    take D; cross pairs contribute o(s)). The ratio supply/demand
    must stay ~1 at every scale for the bulk-budget bar
    (holes = o(sqrt(N))) to hold; a ratio falling with s is a forced
    hole count. D defaults to the empty set (then demand = s).
    Returns per-scale (supply, demand, ratio), exact integers."""
    dM = mm.diff_set(sorted(Mpts))
    D = D or set()
    out = {}
    s = int(math.ceil(math.sqrt(N)))
    while s < N ** 0.75:
        supply = sum(1 for d in dM if d <= s)
        demand = s - sum(1 for d in D if d <= s)
        out[str(s)] = {"supply": supply, "demand": demand,
                       "ratio": supply / max(1, demand)}
        s *= 2
    return out


# ------------------------------------------------------------------ driver

def run_N(N, steps=300000, seed=0):
    rng = random.Random(seed)
    w = int(round(N ** 0.25 / math.sqrt(2.0)))
    L, R, S = mm.build_endpoints(N, w)
    lo, hi = 2 * S, N - 2 * S
    target_total = int(math.floor(math.sqrt(N) + GAMMA_FLOOR * N ** 0.25))
    target_mid = target_total - 2 * w
    Mw = int(round(math.sqrt(2.0) * N ** 0.75))
    hs = []
    h = 2 * int(math.ceil(math.sqrt(N)))
    while h < N ** 0.75:
        hs.append(h)
        h *= 2
    print(f"N={N} w={w} S={S} target_total={target_total} Mw={Mw} hs={hs}",
          flush=True)
    res = {"N": N, "w": w, "S": S, "target_total": target_total, "Mw": Mw,
           "atom_diam_L": max(L) - min(L), "atom_diam_R": max(R) - min(R)}

    # --- initial middles ---
    Mg, _ = mm.family_greedy_left(N, L, R, lo, hi, target_mid)
    print(f"  greedy-left middle |M|={len(Mg)} total={len(Mg) + 2 * w}",
          flush=True)
    Ms, sinfo = mm.family_singer(N, L, R, lo, hi, target_mid)
    print(f"  singer-thinned middle |M|={len(Ms)} total={len(Ms) + 2 * w} "
          f"(dropped {sinfo['thinned_dropped']})", flush=True)

    # --- anneal with atoms fixed, from both inits ---
    for name, M0 in [("greedy", Mg), ("singer", Ms)]:
        st = AnnealState(N, sorted(L + R + M0), sorted(L + R), Mw)
        t0 = time.time()
        best_F, best_pts = anneal(st, target_total, steps, rng)
        dt = time.time() - t0
        meas = measure(N, best_pts, L, R, Mw, hs)
        s0 = max(max(L) - min(L), max(R) - min(R))
        Mpts = sorted(x for x in best_pts if lo <= x <= hi)
        Dset = mm.diff_set(L) | mm.diff_set(R)
        meas["tiling"] = tiling_diagnostic(N, Mpts, s0, Dset)
        meas["anneal_F"] = best_F
        meas["anneal_seconds"] = dt
        res[f"atoms_{name}"] = meas
        print(f"  [atoms+{name}] |A|={meas['size']} "
              f"deficit/N14={meas['size_deficit_per_N14']:.3f} "
              f"delta={meas['delta_bad_window']:.3f} "
              f"gap/Mw={meas['largest_gap_over_Mw']:.3f} "
              f"holes_max={meas['holes'][str(max(hs))]['holes_per_sqrtN']:.2f}/sqrtN "
              f"Dcost={meas['D_defect_cost']:.3f} ({dt:.0f}s)", flush=True)

    # --- control: same annealer, no atoms fixed ---
    st = AnnealState(N, sorted(L + R + Mg), [], Mw)
    t0 = time.time()
    best_F, best_pts = anneal(st, target_total, steps, rng)
    dt = time.time() - t0
    meas = measure(N, best_pts, [], [], Mw, hs)
    meas["anneal_F"] = best_F
    meas["anneal_seconds"] = dt
    res["control_no_atoms"] = meas
    print(f"  [control] |A|={meas['size']} "
          f"deficit/N14={meas['size_deficit_per_N14']:.3f} "
          f"delta={meas['delta_bad_window']:.3f} "
          f"gap/Mw={meas['largest_gap_over_Mw']:.3f} "
          f"holes_max={meas['holes'][str(max(hs))]['holes_per_sqrtN']:.2f}/sqrtN "
          f"Dcost={meas['D_defect_cost']:.3f} ({dt:.0f}s)", flush=True)

    # --- Singer-native baseline (same metrics, atoms = its own extremes) ---
    Mn, ninfo = mm.family_singer_native(N, L, R, lo, hi, target_mid, w)
    Ln, Rn = ninfo["native_L"], ninfo["native_R"]
    meas = measure(N, sorted(Ln + Rn + Mn), Ln, Rn, Mw, hs)
    res["singer_native"] = meas
    print(f"  [singer-native] |A|={meas['size']} "
          f"deficit/N14={meas['size_deficit_per_N14']:.3f} "
          f"delta={meas['delta_bad_window']:.3f} "
          f"gap/Mw={meas['largest_gap_over_Mw']:.3f} "
          f"holes_max={meas['holes'][str(max(hs))]['holes_per_sqrtN']:.2f}/sqrtN "
          f"Dcost={meas['D_defect_cost']:.3f}", flush=True)
    return res


def main():
    Ns = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 \
        else [10000, 65536, 250000]
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 300000
    out = sys.argv[3] if len(sys.argv) > 3 else \
        "middle_fill_forcing_results.json"
    allres = []
    for N in Ns:
        allres.append(run_N(N, steps=steps, seed=1234))
        with open(out, "w") as f:
            json.dump(allres, f, indent=1)
        print(f"  wrote {out}", flush=True)
    print("DONE")


if __name__ == "__main__":
    main()
