#!/usr/bin/env python3
"""
Cyclic-machine particle simulation.

Model
-----
A particle is a cyclic instruction list of length N over
    R=(+1,0,0)  L=(-1,0,0)  U=(0,+1,0)  D=(0,-1,0)  F=(0,0,+1)  B=(0,0,-1)
executed one step of length a per tick tau, then repeated.  Units a=tau=1,
so c = a/tau = 1.  After one period the net displacement is the vector sum
Disp (written Dvec below to avoid clashing with the step name "D"), and the
mean velocity is v = Dvec / N, |v|/c = |Dvec| / N.

Everything is deterministic given SEED.  Exact results come from a counting
DP over displacement vectors (verified against brute-force enumeration for
small N); ensembles come from Monte Carlo with numpy's PCG64 generator.

Outputs (written next to this script): results.json, results.txt
"""

import itertools
import json
import math
import os
from collections import Counter, defaultdict

import numpy as np

SEED = 20261211
HERE = os.path.dirname(os.path.abspath(__file__))

STEP_NAMES = ["R", "L", "U", "D", "F", "B"]
STEPS = np.array(
    [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]],
    dtype=np.int64,
)
STEP_TUPLES = [tuple(int(x) for x in s) for s in STEPS]
NAME_TO_IDX = {n: i for i, n in enumerate(STEP_NAMES)}


def r(x, nd=6):
    """Round floats for JSON; pass ints through."""
    if isinstance(x, (int, np.integer)):
        return int(x)
    return round(float(x), nd)


# --------------------------------------------------------------------------
# Exact counting DP over displacement vectors
# --------------------------------------------------------------------------
def exact_counts(n):
    """counts[dvec] = number of length-n instruction lists with that net
    displacement.  Exact integer arithmetic; sum of counts is 6**n."""
    counts = {(0, 0, 0): 1}
    for _ in range(n):
        nxt = defaultdict(int)
        for (x, y, z), c in counts.items():
            for dx, dy, dz in STEP_TUPLES:
                nxt[(x + dx, y + dy, z + dz)] += c
        counts = dict(nxt)
    return counts


def brute_counts(n):
    counts = Counter()
    for seq in itertools.product(range(6), repeat=n):
        d = [0, 0, 0]
        for s in seq:
            st = STEP_TUPLES[s]
            d[0] += st[0]
            d[1] += st[1]
            d[2] += st[2]
        counts[tuple(d)] += 1
    return dict(counts)


def direction_stats_from_counts(counts):
    """Weighted direction moments over Dvec != 0.
    Isotropic reference: E[dir_i^2]=1/3 each, E[sum_i dir_i^4]=3/5=0.6
    (axis direction gives 1, face diagonal 1/2, body diagonal 1/3)."""
    total = sum(counts.values())
    nz = total - counts.get((0, 0, 0), 0)
    sum4 = 0.0
    comp2 = [0.0, 0.0, 0.0]
    axis_frac = 0
    maxalign = 0.0
    for d, c in counts.items():
        norm2 = d[0] ** 2 + d[1] ** 2 + d[2] ** 2
        if norm2 == 0:
            continue
        w = c / nz
        for i in range(3):
            comp2[i] += w * d[i] ** 2 / norm2
        sum4 += w * sum(di**4 for di in d) / norm2**2
        maxalign += w * max(abs(di) for di in d) / math.sqrt(norm2)
        if sum(1 for di in d if di != 0) == 1:
            axis_frac += c
    return {
        "p_zero_displacement": r(counts.get((0, 0, 0), 0) / total),
        "mean_dir_component_sq": [r(v) for v in comp2],
        "mean_sum_dir_fourth": r(sum4),
        "isotropic_sum_dir_fourth": 0.6,
        "mean_max_axis_alignment": r(maxalign),
        "frac_axis_aligned_displacement": r(axis_frac / nz),
    }


def exact_section():
    out = {"brute_force_check": {}, "by_N": {}, "shells": {}}
    for n in range(1, 8):
        out["brute_force_check"][str(n)] = exact_counts(n) == brute_counts(n)
    for n in [1, 2, 3, 4, 6, 8, 10, 12, 16, 24, 32]:
        counts = exact_counts(n)
        total = 6**n
        assert sum(counts.values()) == total
        speeds = Counter()
        mean_norm = 0.0
        mean_norm2 = 0.0
        for d, c in counts.items():
            norm2 = sum(di * di for di in d)
            speeds[norm2] += c
            mean_norm += c * math.sqrt(norm2)
            mean_norm2 += c * norm2
        mean_norm /= total
        mean_norm2 /= total
        entry = {
            "num_sequences": total,
            "num_displacement_vectors": len(counts),
            "num_distinct_speeds": len(speeds),
            "mean_speed_over_c": r(mean_norm / n),
            "rms_speed_over_c": r(math.sqrt(mean_norm2) / n),
            "rms_speed_theory_1_over_sqrtN": r(1.0 / math.sqrt(n)),
            "max_speed_over_c": r(max(math.sqrt(s) for s in speeds) / n),
        }
        entry.update(direction_stats_from_counts(counts))
        out["by_N"][str(n)] = entry
    # Fixed-|Dvec| shells (exact): is the direction isotropic on a shell?
    for n in [8, 16, 32]:
        counts = exact_counts(n)
        shells = defaultdict(dict)
        for d, c in counts.items():
            shells[sum(di * di for di in d)][d] = c
        rows = []
        for norm2 in sorted(shells):
            if norm2 == 0:
                continue
            shell_counts = shells[norm2]
            prob = sum(shell_counts.values()) / 6**n
            if prob < 0.01:  # only report shells carrying >=1% of mass
                continue
            st = direction_stats_from_counts(shell_counts)
            rows.append(
                {
                    "speed_over_c": r(math.sqrt(norm2) / n),
                    "shell_probability": r(prob),
                    "num_direction_vectors": len(shell_counts),
                    "mean_sum_dir_fourth": st["mean_sum_dir_fourth"],
                    "frac_axis_aligned": st["frac_axis_aligned_displacement"],
                }
            )
        out["shells"][str(n)] = rows
    return out


# --------------------------------------------------------------------------
# Monte Carlo ensembles
# --------------------------------------------------------------------------
def disp_of(seqs):
    """seqs: (M,N) step indices -> (M,3) net displacements."""
    return STEPS[seqs].sum(axis=1)


def path_stats(seqs):
    """Internal fluctuation: deviation of the running position from the
    straight line 0 -> Dvec (sampled at ticks 1..N)."""
    m, n = seqs.shape
    pos = np.cumsum(STEPS[seqs], axis=1).astype(float)  # (M,N,3)
    dvec = pos[:, -1, :]
    frac = (np.arange(1, n + 1) / n)[None, :, None]
    dev = pos - frac * dvec[:, None, :]
    dev_norm = np.linalg.norm(dev, axis=2)
    return {
        "rms_deviation_from_straight_line": r(np.sqrt((dev_norm**2).mean())),
        "mean_max_deviation": r(dev_norm.max(axis=1).mean()),
        "rms_transverse_position": r(
            np.sqrt((pos[:, :, 1] ** 2 + pos[:, :, 2] ** 2).mean())
        ),
    }


def ensemble_section(rng):
    out = {"unconditional_fixed_N": {}, "fixed_displacement": {},
           "fixed_displacement_pair_construction": {}}
    samples = 60000
    for n in [4, 8, 16, 32, 64, 128, 256]:
        seqs = rng.integers(0, 6, size=(samples, n))
        dvec = disp_of(seqs).astype(float)
        speed = np.linalg.norm(dvec, axis=1) / n
        nz = np.linalg.norm(dvec, axis=1) > 0
        dirs = dvec[nz] / np.linalg.norm(dvec[nz], axis=1, keepdims=True)
        out["unconditional_fixed_N"][str(n)] = {
            "samples": samples,
            "mean_speed_over_c": r(speed.mean()),
            "rms_speed_over_c": r(np.sqrt((speed**2).mean())),
            "rms_theory_1_over_sqrtN": r(1.0 / math.sqrt(n)),
            "speed_sd": r(speed.std()),
            "speed_quantiles_5_25_50_75_95": [
                r(q) for q in np.quantile(speed, [0.05, 0.25, 0.5, 0.75, 0.95])
            ],
            "frac_speed_above_0.5c": r((speed > 0.5).mean()),
            "frac_speed_above_0.9c": r((speed > 0.9).mean()),
            "max_speed_seen": r(speed.max()),
            "mean_disp_component_variance_over_N": [
                r(v) for v in dvec.var(axis=0) / n
            ],
            "variance_theory": r(1.0 / 3.0),
            "mean_dir_component_sq": [r(v) for v in (dirs**2).mean(axis=0)],
            "mean_sum_dir_fourth": r((dirs**4).sum(axis=1).mean()),
            "isotropic_sum_dir_fourth": 0.6,
            "mean_max_axis_alignment": r(np.abs(dirs).max(axis=1).mean()),
        }
    # Fixed net displacement: exact uniform conditional sampling.
    # At each tick choose the next step with probability proportional to
    # the exact number of completions (counting DP) that still reach the
    # target.  Velocity is fixed by construction; the nontrivial content
    # is the internal path fluctuation and step composition.
    for target in [(0, 0, 0), (4, 0, 0), (8, 0, 0)]:
        n, want = 16, 4000
        completions = [exact_counts(r) for r in range(n + 1)]
        seqs = np.empty((want, n), dtype=np.int64)
        for i in range(want):
            cur = (0, 0, 0)
            for pos in range(n):
                rem = n - pos - 1
                weights = []
                for dx, dy, dz in STEP_TUPLES:
                    need = (target[0] - cur[0] - dx,
                            target[1] - cur[1] - dy,
                            target[2] - cur[2] - dz)
                    weights.append(completions[rem].get(need, 0))
                draw = int(rng.integers(0, sum(weights)))
                acc = 0
                for idx, wgt in enumerate(weights):
                    acc += wgt
                    if draw < acc:
                        seqs[i, pos] = idx
                        st = STEP_TUPLES[idx]
                        cur = (cur[0] + st[0], cur[1] + st[1], cur[2] + st[2])
                        break
            assert cur == target
        counts_mean = np.array(
            [(seqs == i).sum(axis=1).mean() for i in range(6)]
        )
        entry = {
            "N": n,
            "target_displacement": list(target),
            "speed_over_c": r(np.linalg.norm(target) / n),
            "samples": want,
            "exact_probability_of_target": r(
                exact_counts(n).get(target, 0) / 6**n, 8
            ),
            "mean_step_counts_R_L_U_D_F_B": [r(v, 3) for v in counts_mean],
        }
        entry.update(path_stats(seqs))
        out["fixed_displacement"][str(target)] = entry
    # Pair construction: base steps for the target displacement plus random
    # cancelling pairs, shuffled.  NOT the uniform conditional ensemble;
    # included to show ensemble-definition dependence and to reach
    # displacements rejection sampling cannot.
    for n, target in [(16, (4, 0, 0)), (64, (0, 0, 0)), (64, (16, 0, 0)),
                      (64, (48, 0, 0)), (64, (64, 0, 0))]:
        want = 4000
        base = []
        for axis in range(3):
            step = 2 * axis if target[axis] >= 0 else 2 * axis + 1
            base += [step] * abs(target[axis])
        n_pairs = (n - len(base)) // 2
        assert len(base) + 2 * n_pairs == n
        seqs = np.empty((want, n), dtype=np.int64)
        for i in range(want):
            seq = list(base)
            for _ in range(n_pairs):
                axis = int(rng.integers(0, 3))
                seq += [2 * axis, 2 * axis + 1]
            seqs[i] = rng.permutation(seq)
        counts_mean = np.array(
            [(seqs == i).sum(axis=1).mean() for i in range(6)]
        )
        entry = {
            "N": n,
            "target_displacement": list(target),
            "speed_over_c": r(np.linalg.norm(target) / n),
            "samples": want,
            "mean_step_counts_R_L_U_D_F_B": [r(v, 3) for v in counts_mean],
        }
        entry.update(path_stats(seqs))
        out["fixed_displacement_pair_construction"][f"N{n}_{target}"] = entry
    # Uniform-on-sphere reference for the direction moments.
    g = rng.normal(size=(200000, 3))
    g /= np.linalg.norm(g, axis=1, keepdims=True)
    out["isotropic_direction_reference"] = {
        "samples": 200000,
        "mean_dir_component_sq": [r(v) for v in (g**2).mean(axis=0)],
        "mean_sum_dir_fourth": r((g**4).sum(axis=1).mean()),
        "mean_max_axis_alignment": r(np.abs(g).max(axis=1).mean()),
    }
    return out


def photon_section():
    """Deterministic 'photon-like' lists: how close to c, in which
    directions, and how straight is the path within one period?"""
    def describe(name, seq_names):
        seq = np.array([[NAME_TO_IDX[s] for s in seq_names]])
        dvec = disp_of(seq)[0].astype(float)
        n = len(seq_names)
        pos = np.cumsum(STEPS[seq[0]], axis=0).astype(float)
        frac = (np.arange(1, n + 1) / n)[:, None]
        dev = pos - frac * dvec[None, :]
        return {
            "sequence_period": "".join(seq_names),
            "N": n,
            "displacement": [int(v) for v in dvec],
            "speed_over_c": r(np.linalg.norm(dvec) / n),
            "direction": [r(v) for v in dvec / np.linalg.norm(dvec)]
            if np.linalg.norm(dvec) > 0 else None,
            "max_deviation_from_straight_line": r(
                np.linalg.norm(dev, axis=1).max()
            ),
        }

    rows = [
        describe("all R", ["R"] * 24),
        describe("R,U alternating (face diagonal)", ["R", "U"] * 12),
        describe("R,U,F cycle (body diagonal)", ["R", "U", "F"] * 8),
        describe("3R+1U repeat", ["R", "R", "R", "U"] * 6),
        describe("23R+1U", ["R"] * 23 + ["U"]),
        describe("12R+12U blocked", ["R"] * 12 + ["U"] * 12),
        describe("11R+1L+12U mixed", ["R"] * 11 + ["L"] + ["U"] * 12),
    ]
    # Fastest possible mean speed in a given direction u: every step should
    # maximise step.u, so v_max(u)/c = max_i |u_i| for unit u.
    dirs = {
        "axis (1,0,0)": (1, 0, 0),
        "face diagonal (1,1,0)/sqrt2": (1, 1, 0),
        "body diagonal (1,1,1)/sqrt3": (1, 1, 1),
        "generic (2,1,1)/sqrt6": (2, 1, 1),
        "generic (3,2,1)/sqrt14": (3, 2, 1),
    }
    vmax = {}
    for name, u in dirs.items():
        u = np.array(u, dtype=float)
        u /= np.linalg.norm(u)
        vmax[name] = r(np.abs(u).max())
    return {"sequences": rows, "max_speed_in_direction_over_c": vmax}


# --------------------------------------------------------------------------
# Circles, helices, waves: FFT + autocorrelation
# --------------------------------------------------------------------------
def spectral_stats(seq_names, repeats=64):
    """Repeat the period, take positions each tick, FFT the transverse
    complex signal w = (x - mean drift) + i(y - mean drift) after removing
    the per-period linear drift in x and y; also autocorrelation of w."""
    seq = np.array([NAME_TO_IDX[s] for s in seq_names])
    period = len(seq)
    steps = np.tile(STEPS[seq], (repeats, 1)).astype(float)
    pos = np.cumsum(steps, axis=0)
    dvec_period = STEPS[seq].sum(axis=0).astype(float)
    t = np.arange(1, len(pos) + 1)
    detrended = pos - np.outer(t / period, dvec_period)
    w = detrended[:, 0] + 1j * detrended[:, 1]
    w = w - w.mean()
    spectrum = np.fft.fft(w)
    power = np.abs(spectrum) ** 2
    power[0] = 0.0
    freqs = np.fft.fftfreq(len(w))  # cycles per tick
    peak = int(np.argmax(power))
    # Power at the fundamental 1/period (both signs) vs total.
    fund_mask = np.isclose(np.abs(freqs), 1.0 / period)
    harm3_mask = np.isclose(np.abs(freqs), 3.0 / period)
    total_power = power.sum()
    # Normalised autocorrelation of w at lags 0..2*period.
    denom = np.sum(np.abs(w) ** 2)
    autocorr = []
    for lag in range(0, 2 * period + 1):
        if lag == 0:
            autocorr.append(1.0)
        else:
            autocorr.append(
                float(np.real(np.sum(np.roll(w, -lag) * np.conj(w))) / denom)
            )
    # Transverse radius about the drift axis (centroid of one period).
    one = np.cumsum(STEPS[seq], axis=0).astype(float)
    frac = (np.arange(1, period + 1) / period)[:, None]
    dev = one - frac * dvec_period[None, :]
    radius = np.linalg.norm(dev[:, :2], axis=1)
    return {
        "period_ticks": period,
        "displacement_per_period": [int(v) for v in dvec_period],
        "speed_over_c": r(np.linalg.norm(dvec_period) / period),
        "fft_peak_freq_cycles_per_tick": r(freqs[peak]),
        "fft_peak_period_ticks": r(1.0 / abs(freqs[peak])) if freqs[peak] else None,
        "fft_fundamental_power_fraction": r(power[fund_mask].sum() / total_power)
        if total_power > 0 else None,
        "fft_third_harmonic_power_fraction": r(power[harm3_mask].sum() / total_power)
        if total_power > 0 else None,
        "autocorr_at_half_period": r(autocorr[period // 2]) if period % 2 == 0 else None,
        "autocorr_at_one_period": r(autocorr[period]),
        "rms_transverse_radius": r(np.sqrt((radius**2).mean())),
        "max_transverse_radius": r(radius.max()),
    }


def wave_section():
    out = {"square_loops_closed": {}, "helices": {}, "travelling_waves": {}}
    for s in [1, 2, 3, 4, 6, 8]:
        seq = ["R"] * s + ["U"] * s + ["L"] * s + ["D"] * s
        entry = spectral_stats(seq)
        entry["side_s"] = s
        out["square_loops_closed"][f"s={s}"] = entry
    # Helix: square loop of side s in xy plus t forward steps per turn.
    # Wavelength (z advance per turn) = t*a; momentum proxy p = |Dvec| = t.
    for s in [1, 2, 4]:
        for t in [1, 2, 4, 8]:
            seq = ["R"] * s + ["U"] * s + ["L"] * s + ["D"] * s + ["F"] * t
            entry = spectral_stats(seq)
            entry.update(
                {
                    "loop_side_s": s,
                    "forward_steps_t": t,
                    "wavelength_z_advance_per_turn": t,
                    "momentum_proxy_p_equals_abs_disp": t,
                    "lambda_times_p": t * t,
                    "E_proxy_N": len(seq),
                    "m_proxy_N_minus_p": len(seq) - t,
                }
            )
            out["helices"][f"s={s},t={t}"] = entry
    # Travelling transverse wave advancing along x: R^k U R^k D.
    for k in [1, 2, 3, 5, 8]:
        seq = ["R"] * k + ["U"] + ["R"] * k + ["D"]
        entry = spectral_stats(seq)
        entry.update(
            {
                "k": k,
                "wavelength_x_advance_per_period": 2 * k,
                "momentum_proxy_p_equals_abs_disp": 2 * k,
                "lambda_times_p": 4 * k * k,
            }
        )
        out["travelling_waves"][f"k={k}"] = entry
    return out


# --------------------------------------------------------------------------
# Speed quantization
# --------------------------------------------------------------------------
def reachable_speeds_characterisation(n):
    """Dvec reachable in exactly n steps iff |Dvec|_1 <= n and
    n - |Dvec|_1 is even (base steps + cancelling pairs).  Returns the set
    of |Dvec|^2 values.  Verified against the exact DP for n <= 20 in
    speed_section()."""
    norms2 = set()
    directions = set()
    for x in range(-n, n + 1):
        for y in range(-(n - abs(x)), n - abs(x) + 1):
            rem = n - abs(x) - abs(y)
            for z in range(-rem, rem + 1):
                if (n - (abs(x) + abs(y) + abs(z))) % 2 != 0:
                    continue
                norms2.add(x * x + y * y + z * z)
                if (x, y, z) != (0, 0, 0):
                    g = math.gcd(math.gcd(abs(x), abs(y)), abs(z))
                    directions.add((x // g, y // g, z // g))
    return norms2, directions


def speed_section():
    out = {"characterisation_verified_vs_DP_up_to_N": None, "by_N": {}}
    verified = True
    for n in range(1, 21):
        dp_norms2 = {sum(di * di for di in d) for d in exact_counts(n)}
        char_norms2, _ = reachable_speeds_characterisation(n)
        verified &= dp_norms2 == char_norms2
    out["characterisation_verified_vs_DP_up_to_N"] = 20 if verified else "FAILED"
    for n in [4, 5, 8, 10, 15, 16, 20, 32, 50, 51, 100]:
        norms2, directions = reachable_speeds_characterisation(n)
        speeds = sorted(math.sqrt(s) / n for s in norms2)
        gaps = [b - a for a, b in zip(speeds, speeds[1:])]
        def gap_near(v):
            i = min(range(len(speeds)), key=lambda i: abs(speeds[i] - v))
            lo = speeds[i] - speeds[i - 1] if i > 0 else None
            hi = speeds[i + 1] - speeds[i] if i + 1 < len(speeds) else None
            return {"nearest_speed": r(speeds[i]), "gap_below": r(lo) if lo else None,
                    "gap_above": r(hi) if hi else None}
        out["by_N"][str(n)] = {
            "num_distinct_speeds": len(speeds),
            "num_distinct_directions": len(directions),
            "smallest_nonzero_speed": r(next(v for v in speeds if v > 0)),
            "first_12_speeds": [r(s) for s in speeds[:12]],
            "max_gap_between_adjacent_speeds": r(max(gaps)),
            "mean_gap": r(np.mean(gaps)),
            "gap_near_v_0.1": gap_near(0.1),
            "gap_near_v_0.5": gap_near(0.5),
            "gap_near_v_0.9": gap_near(0.9),
            "largest_speeds_below_c": [r(s) for s in speeds[-4:]],
        }
    return out


# --------------------------------------------------------------------------
# E - p - m relation
# --------------------------------------------------------------------------
def epm_section():
    out = {"exact_ensembles": {}, "ratio_table": {}, "counterexamples": {}}
    for n in [8, 16, 32]:
        counts = exact_counts(n)
        total = 6**n
        # Definitions: E=N, p=|Dvec|; candidate masses:
        #   m_lin   = N - p
        #   m_pair  = paired steps = N - |Dvec|_1
        #   m_half  = (N - |Dvec|_1)/2   (number of cancelling pairs)
        # Residual R = E^2 - p^2 - m^2; relativistic relation wants R=0.
        acc = {k: [0.0, 0.0, 0.0] for k in ["m_lin", "m_pair", "m_halfpair"]}
        exact_frac = {"m_lin": 0, "m_pair": 0, "m_halfpair": 0}
        for d, c in counts.items():
            w = c / total
            p = math.sqrt(sum(di * di for di in d))
            l1 = sum(abs(di) for di in d)
            masses = {
                "m_lin": n - p,
                "m_pair": n - l1,
                "m_halfpair": (n - l1) / 2.0,
            }
            for k, m in masses.items():
                resid = n * n - p * p - m * m
                acc[k][0] += w * resid
                acc[k][1] += w * abs(resid)
                acc[k][2] += w * (resid / (n * n)) ** 2
                if abs(resid) < 1e-9:
                    exact_frac[k] += c
        entry = {}
        for k in acc:
            entry[k] = {
                "mean_residual_E2_minus_p2_minus_m2": r(acc[k][0], 4),
                "mean_abs_residual": r(acc[k][1], 4),
                "rms_relative_residual_over_E2": r(math.sqrt(acc[k][2])),
                "frac_sequences_satisfying_exactly": r(exact_frac[k] / total, 8),
            }
        # m_sqrt = sqrt(N^2-p^2) satisfies the relation by construction.
        entry["m_sqrt_tautological"] = {"residual": 0.0}
        out["exact_ensembles"][str(n)] = entry
    # Mass the relation would require vs m_lin, as a function of beta=p/N:
    # m_needed/m_lin = sqrt((1+beta)/(1-beta)).
    for beta in [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 0.99]:
        out["ratio_table"][str(beta)] = {
            "m_needed_over_N": r(math.sqrt(1 - beta * beta)),
            "m_lin_over_N": r(1 - beta),
            "ratio_needed_over_lin": r(math.sqrt((1 + beta) / (1 - beta)))
            if beta < 1 else None,
        }
    # Same E and p, different paired-step count (so m_pair is not a
    # function of E,p): N=9, Dvec=(3,0,0) vs (2,2,1), both |Dvec|=3.
    # Same paired count, different p: N=5, Dvec=(3,0,0) vs (1,1,1).
    def example(n, dvec):
        p = math.sqrt(sum(di * di for di in dvec))
        l1 = sum(abs(di) for di in dvec)
        return {"N": n, "displacement": list(dvec), "p": r(p),
                "paired_steps_N_minus_L1": n - l1,
                "m_needed_sqrt_E2_minus_p2": r(math.sqrt(n * n - p * p))}
    out["counterexamples"] = {
        "same_E_same_p_different_pairs": [example(9, (3, 0, 0)),
                                          example(9, (2, 2, 1))],
        "same_E_same_pairs_different_p": [example(5, (3, 0, 0)),
                                          example(5, (1, 1, 1))],
    }
    return out


# --------------------------------------------------------------------------
def main():
    rng = np.random.default_rng(SEED)
    results = {
        "model": {
            "steps": {n: list(STEP_TUPLES[i]) for i, n in enumerate(STEP_NAMES)},
            "units": "a=tau=1, c=1; v/c = |Dvec|/N for period-N list",
            "seed": SEED,
            "rng": "numpy PCG64 via default_rng(SEED)",
        },
        "exact_small_N": exact_section(),
        "ensembles": ensemble_section(rng),
        "photon_like": photon_section(),
        "waves": wave_section(),
        "speed_quantization": speed_section(),
        "energy_momentum_mass": epm_section(),
    }
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(results, f, indent=2)

    lines = []
    def add(s=""):
        lines.append(s)

    add("CYCLIC-MACHINE PARTICLE SIMULATION")
    add(f"seed={SEED}  units a=tau=c=1  v/c=|Dvec|/N")
    add()
    add("== Exact enumeration (counting DP, brute-force checked N<=7) ==")
    add(f"brute-force agreement: {results['exact_small_N']['brute_force_check']}")
    for n, e in results["exact_small_N"]["by_N"].items():
        add(f"N={n:>3} mean v/c={e['mean_speed_over_c']:.4f} "
            f"rms={e['rms_speed_over_c']:.4f} (1/sqrtN="
            f"{e['rms_speed_theory_1_over_sqrtN']:.4f}) "
            f"P(Dvec=0)={e['p_zero_displacement']:.5f} "
            f"sum-dir^4={e['mean_sum_dir_fourth']:.4f} (isotropic 0.6000) "
            f"axis-aligned frac={e['frac_axis_aligned_displacement']:.4f}")
    add()
    add("== Monte Carlo, unconditional fixed N (60000 samples each) ==")
    for n, e in results["ensembles"]["unconditional_fixed_N"].items():
        add(f"N={n:>3} mean v/c={e['mean_speed_over_c']:.4f} "
            f"rms={e['rms_speed_over_c']:.4f} sd={e['speed_sd']:.4f} "
            f"P(v>0.5c)={e['frac_speed_above_0.5c']:.5f} "
            f"P(v>0.9c)={e['frac_speed_above_0.9c']:.6f} "
            f"max seen={e['max_speed_seen']:.4f} "
            f"sum-dir^4={e['mean_sum_dir_fourth']:.4f}")
    add()
    add("== Fixed displacement, exact conditional sampling (N=16) ==")
    for k, e in results["ensembles"]["fixed_displacement"].items():
        add(f"Dvec={k} v/c={e['speed_over_c']:.3f} "
            f"P(target)={e['exact_probability_of_target']:.6f} "
            f"rms deviation from straight line="
            f"{e['rms_deviation_from_straight_line']:.3f} "
            f"mean max deviation={e['mean_max_deviation']:.3f}")
    add()
    add("== Fixed displacement, pair construction ==")
    for k, e in results["ensembles"]["fixed_displacement_pair_construction"].items():
        add(f"{k} v/c={e['speed_over_c']:.3f} "
            f"rms deviation={e['rms_deviation_from_straight_line']:.3f} "
            f"mean max deviation={e['mean_max_deviation']:.3f}")
    add()
    add("== Photon-like deterministic lists ==")
    for e in results["photon_like"]["sequences"]:
        add(f"{e['sequence_period'][:28]:<28} N={e['N']} "
            f"Dvec={e['displacement']} v/c={e['speed_over_c']:.4f} "
            f"max deviation={e['max_deviation_from_straight_line']:.3f}")
    add(f"max v/c by direction: "
        f"{results['photon_like']['max_speed_in_direction_over_c']}")
    add()
    add("== Square loops (closed, Dvec=0) ==")
    for k, e in results["waves"]["square_loops_closed"].items():
        add(f"{k} period={e['period_ticks']} FFT peak period="
            f"{e['fft_peak_period_ticks']} fundamental power frac="
            f"{e['fft_fundamental_power_fraction']:.4f} 3rd harmonic="
            f"{e['fft_third_harmonic_power_fraction']:.4f} "
            f"autocorr(half period)={e['autocorr_at_half_period']} "
            f"rms radius={e['rms_transverse_radius']:.3f}")
    add()
    add("== Helices: square loop side s + t forward steps ==")
    for k, e in results["waves"]["helices"].items():
        add(f"{k} N={e['period_ticks']} v/c={e['speed_over_c']:.4f} "
            f"lambda={e['wavelength_z_advance_per_turn']} "
            f"p={e['momentum_proxy_p_equals_abs_disp']} "
            f"lambda*p={e['lambda_times_p']} "
            f"FFT peak period={e['fft_peak_period_ticks']} "
            f"fundamental power frac={e['fft_fundamental_power_fraction']:.4f}")
    add()
    add("== Travelling waves R^k U R^k D ==")
    for k, e in results["waves"]["travelling_waves"].items():
        add(f"{k} N={e['period_ticks']} v/c={e['speed_over_c']:.4f} "
            f"lambda={e['wavelength_x_advance_per_period']} "
            f"p={e['momentum_proxy_p_equals_abs_disp']} "
            f"lambda*p={e['lambda_times_p']}")
    add()
    add("== Speed quantization ==")
    add(f"reachability characterisation verified vs DP up to N="
        f"{results['speed_quantization']['characterisation_verified_vs_DP_up_to_N']}")
    for n, e in results["speed_quantization"]["by_N"].items():
        add(f"N={n:>3} distinct speeds={e['num_distinct_speeds']} "
            f"directions={e['num_distinct_directions']} "
            f"smallest nonzero={e['smallest_nonzero_speed']:.5f} "
            f"max gap={e['max_gap_between_adjacent_speeds']:.5f} "
            f"mean gap={e['mean_gap']:.5f} "
            f"gap near 0.5c: below={e['gap_near_v_0.5']['gap_below']} "
            f"above={e['gap_near_v_0.5']['gap_above']}")
    add()
    add("== E-p-m: E=N, p=|Dvec|, residual E^2-p^2-m^2 ==")
    for n, e in results["energy_momentum_mass"]["exact_ensembles"].items():
        for k in ["m_lin", "m_pair", "m_halfpair"]:
            v = e[k]
            add(f"N={n} {k:<11} mean residual={v['mean_residual_E2_minus_p2_minus_m2']:.3f} "
                f"rms relative={v['rms_relative_residual_over_E2']:.4f} "
                f"frac exact={v['frac_sequences_satisfying_exactly']:.6f}")
    add(f"m_needed/m_lin by beta: " + ", ".join(
        f"{b}:{v['ratio_needed_over_lin']}"
        for b, v in results["energy_momentum_mass"]["ratio_table"].items()))

    text = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "results.txt"), "w") as f:
        f.write(text)
    print(text)


if __name__ == "__main__":
    main()
