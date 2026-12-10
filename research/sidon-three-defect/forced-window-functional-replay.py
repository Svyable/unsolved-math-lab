#!/usr/bin/env python3
"""Forced-window functional: finite-scale checks for the three killed definitions.

Stdlib only. Exhaustive linear Sidon sets B subset [0, v-1] for odd v <= 19
(10,262 nonempty sets, same corpus scale as DEFECT-TRANSPORT.md), plus the
Singer perfect sets q = 2, 3, 4 (v = 7, 13, 21).

Checks (each is a definitional fact underwriting a KILL in
FORCED-WINDOW-FUNCTIONAL.md):
  K-a  Short coverage does not force a window defect: Singer sets have
       complete short coverage, zero flux cost, and small window defect;
       and the minimum window defect over ALL sets with complete short
       coverage is small (a non-Singer witness exists).
  K-b  Bulk capacity is ample: for every set, the doubled-class count P
       is at least 2x the injected-partner count (h = 2); the minimum
       ratio P/injected over sets with injected > 0 is reported.
  K-c  Flux cost does not detect bad windows: the maximum flux cost among
       sets with below-median window defect is a large fraction of the
       overall maximum flux cost.
  Sanity: P = T + 2Q on every set (pairing identity, eb65857).
"""
import math

SINGER = {7: [0, 1, 3], 13: [0, 1, 3, 9], 21: [0, 1, 4, 14, 16]}


def is_sidon(B):
    seen = set()
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            d = B[j] - B[i]
            if d in seen:
                return False
            seen.add(d)
    return True


def diffs(B):
    s = set()
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            s.add(B[j] - B[i])
    return s


def eta_list(B, v):
    """eta(d) for d = 1..T, T = (v-1)//2. r(d) = 1_{d in D} + 1_{v-d in D}."""
    D = diffs(B)
    T = (v - 1) // 2
    return [(1 if d in D else 0) + (1 if (v - d) in D else 0) - 1
            for d in range(1, T + 1)]


def flux_cost(B, v):
    eta = eta_list(B, v)
    J, F = 0, 0
    for e in eta:
        J += e
        F += abs(J)
    return F


def window_defect(B, v):
    """W = max over cyclic windows [x, x+w) of |count - m*w/v| / sqrt(m).
    m < 2 -> 0. Cyclic windows: starts x in [0, v), widths w in 1..v."""
    m = len(B)
    if m < 2:
        return 0.0
    S = set(B)
    worst = 0.0
    for w in range(1, v + 1):
        exp = m * w / v
        for x in range(v):
            c = sum(1 for t in range(w) if (x + t) % v in S)
            dev = abs(c - exp) / math.sqrt(m)
            if dev > worst:
                worst = dev
    return worst


def short_coverage(B, v):
    """Fraction of d <= H_short present as a (linear) difference, H_short = isqrt(v)."""
    import math as _m
    D = diffs(B)
    H = max(1, _m.isqrt(v))
    return sum(1 for d in range(1, H + 1) if d in D) / H


def triple_patterns(B, H):
    """Set of realized gap-patterns (y-x, z-y) for x<y<z in B with z-x <= H."""
    pats = set()
    n = len(B)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                x, y, z = B[i], B[j], B[k]
                if z - x <= H:
                    pats.add((y - x, z - y))
    return pats


def endpoint_triple_patterns(E, B, H):
    """Joint patterns (x-e, y-x) for e in E and x<y in B with y-e <= H."""
    pats = set()
    for e in E:
        for x in B:
            if e < x:
                for y in B:
                    if x < y and y - e <= H:
                        pats.add((x - e, y - x))
    return sorted(pats)


def pairing(B, v):
    """Return (P, T3, Q): doubled classes, three-mark classes, four-sets.
    A doubled class d has exactly two realizing pairs; they share a mark
    (three-mark) or are disjoint (four-mark quadruple, counted once)."""
    D = diffs(B)
    T = (v - 1) // 2
    P = T3 = 0
    quads = set()
    pos = set(B)
    for d in range(1, T + 1):
        if (d in D) and ((v - d) in D):
            P += 1
            pairs = []
            for a in B:
                if a + d in pos:
                    pairs.append((a, a + d))
                if a + (v - d) in pos:
                    pairs.append((a, a + (v - d)))
            assert len(pairs) == 2, (B, v, d, pairs)
            (a1, b1), (a2, b2) = pairs
            marks = {a1, b1, a2, b2}
            if len(marks) == 3:
                T3 += 1
            else:
                assert len(marks) == 4
                quads.add(tuple(sorted(marks)))
    return P, T3, len(quads)


def injected(B, v, h=2):
    """Isolated short case-A classes at threshold h and their distinct
    injected bulk partners d' = min(b-l, r-a) >= h.
    Case-A quadruple l<a<b<r with (r-l)+(b-a) = v, inner d = b-a < h,
    isolated iff a-l >= h and r-b >= h."""
    n = len(B)
    partners = set()
    n_iso = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for l in range(k + 1, n):
                    ll, a, b, r = B[i], B[j], B[k], B[l]
                    if (r - ll) + (b - a) != v:
                        continue
                    d = b - a
                    if d >= h:
                        continue
                    if a - ll >= h and r - b >= h:
                        n_iso += 1
                        partners.add(min(b - ll, r - a))
    return n_iso, partners


def esc_data(L, R):
    """Return (Esc, I, C) for endpoint offset lists L, R."""
    I = diffs(L) | diffs(R)
    C = {1 + x + y for x in L for y in R}
    return sorted(C - I), I, C


def owner_pair(A, d):
    """First (x, y) in A with y - x = d, or None."""
    pos = set(A)
    for x in A:
        if x + d in pos:
            return (x, x + d)
    return None


def mark_shell(S, j):
    """Marks of S in dyadic shell j: 2^j <= x+1 < 2^(j+1)."""
    lo, hi = 1 << j, 1 << (j + 1)
    return sum(1 for x in S if lo <= x + 1 < hi)


def max_shell(L, R, J):
    return max(max(mark_shell(L, j), mark_shell(R, j)) for j in range(J + 1))


def ledger(A, L, R, J):
    """Multiscale ownership ledger: [(owned_j, unowned_j)] for j = 0..J."""
    E, _, _ = esc_data(L, R)
    out = []
    for j in range(J + 1):
        lo, hi = 1 << j, 1 << (j + 1)
        o = u = 0
        for c in E:
            if lo <= c < hi:
                if owner_pair(A, c) is not None:
                    o += 1
                else:
                    u += 1
        out.append((o, u))
    return out


def overlap_triples(EL, ER, B, N):
    """(a, b, x, y) with x + a + N == y + b: P_L cap P_R with labels."""
    out = []
    for a in EL:
        for b in ER:
            for x in B:
                for y in B:
                    if x + a + N == y + b:
                        out.append((a, b, x, y))
    return out


def ownership_checks():
    """K-e: exhaustive ownership inequalities on linear Sidon subsets of
    [0, N-1], N = 1..12 (1,368 sets, same corpus as OWNERSHIP-ESCAPE-
    DICHOTOMY.md §5), canonical endpoint strips E_L = A cap [0, w],
    E_R = A cap [N-1-w, N-1] for 1 <= w with 2w < N-1.
    Checks per strip case: shell bound K^2 <= 2E + d^2, matching bound
    |I cap C| <= 9nK, full inequality 2738E + 1369d^2 >= n^2, ledger
    partition (sum of ledger entries = |Esc|), and every overlap entry's
    seam distance in Esc."""
    n_sets = 0
    n_cases = 0
    n_esc_pos = 0
    min_slack = 10 ** 9
    min_slack_case = None
    max_overlap = 0
    for N in range(1, 13):
        for mask in range(1 << N):
            A = [i for i in range(N) if mask >> i & 1]
            if not is_sidon(A):
                continue
            n_sets += 1
            for w in range(1, (N - 1) // 2 + 1):
                if 2 * w >= N - 1:
                    continue
                EL = [x for x in A if x <= w]
                ER = [x for x in A if x >= N - 1 - w]
                if not EL or not ER:
                    continue
                L = EL
                R = [N - 1 - b for b in ER]
                B = [x for x in A if x not in EL and x not in ER]
                E, I, C = esc_data(L, R)
                l, r = len(L), len(R)
                n, d = l + r, abs(l - r)
                e = len(E)
                J = max([0] + [(x + 1).bit_length() for x in L + R])
                K = max_shell(L, R, J)
                n_cases += 1
                if e > 0:
                    n_esc_pos += 1
                # shell bound (dichotomy §2, simplified: K^2 <= 2E + d^2)
                assert K * K <= 2 * e + d * d, ("shell bound fails", A, N, w, K, e, d)
                # matching bound (comparable-scale §1)
                assert len(I & C) <= 9 * n * K, ("matching bound fails", A, N, w)
                # full inequality 2738E + 1369d^2 >= n^2
                slack = 2738 * e + 1369 * d * d - n * n
                assert slack >= 0, ("full inequality fails", A, N, w)
                if slack < min_slack:
                    min_slack, min_slack_case = slack, (list(A), N, w, e, K)
                # ledger partition: sum of (owned + unowned) over shells = |Esc|
                JL = max([0] + [c.bit_length() for c in E])
                led = ledger(A, L, R, JL)
                assert sum(o + u for (o, u) in led) == e, ("ledger partition fails", A, N, w)
                # overlap entries are labelled owned escaped seam distances
                ov = overlap_triples(EL, ER, B, N)
                max_overlap = max(max_overlap, len(ov))
                Eset = set(E)
                for (a, b, x, y) in ov:
                    assert y - x in Eset, ("overlap distance not escaped", A, N, w, (a, b, x, y))
                    assert owner_pair(A, y - x) == (x, y), ("overlap owner mismatch", A, N, w)
    print(f"K-e sets={n_sets} strip_cases={n_cases} esc_pos={n_esc_pos} "
          f"min_slack={min_slack} case={min_slack_case} max_overlap={max_overlap}")
    assert n_sets == 1368, n_sets
    return n_cases


def main():
    total = 0
    singer_rows = {}
    minW_fullcov = (1e9, None, None)   # (W, B, v) over sets with coverage 1
    min_ratio = (1e9, None, None, None)  # (P/injected, B, v, injected)
    maxF = 0
    Ws = []
    rows = []
    for v in [3, 5, 7, 9, 11, 13, 15, 17, 19]:
        for mask in range(1, 1 << v):
            B = [i for i in range(v) if mask >> i & 1]
            if len(B) < 2 or not is_sidon(B):
                continue
            total += 1
            P, T3, Q = pairing(B, v)
            assert P == T3 + 2 * Q, ("P=T+2Q fails", B, v, P, T3, Q)
            F = flux_cost(B, v)
            W = window_defect(B, v)
            cov = short_coverage(B, v)
            Ws.append(W)
            maxF = max(maxF, F)
            if cov == 1.0 and W < minW_fullcov[0]:
                minW_fullcov = (W, list(B), v)
            n_iso, partners = injected(B, v, h=2)
            if partners:
                ratio = P / len(partners)
                if ratio < min_ratio[0]:
                    min_ratio = (ratio, list(B), v, len(partners))
            rows.append((B, v, F, W))
        print(f"v={v} done, total={total}", flush=True)
    for v, B in SINGER.items():
        assert is_sidon(B)
        singer_rows[v] = (flux_cost(B, v), window_defect(B, v),
                          short_coverage(B, v), pairing(B, v))
    Ws_sorted = sorted(Ws)
    medW = Ws_sorted[len(Ws_sorted) // 2]
    maxF_lowW = max(F for (B, v, F, W) in rows if W <= medW)
    print(f"sets={total} singer={singer_rows}")
    print(f"K-a minW among coverage==1: W={minW_fullcov[0]:.4f} B={minW_fullcov[1]} v={minW_fullcov[2]}")
    print(f"K-b min P/injected (h=2): ratio={min_ratio[0]:.3f} B={min_ratio[1]} v={min_ratio[2]} injected={min_ratio[3]}")
    print(f"K-c medianW={medW:.4f} maxF={maxF} maxF among W<=median={maxF_lowW} "
          f"fraction={maxF_lowW / maxF:.3f}")
    # K-d: triple patterns are NOT determined by pair data. B and B' have the
    # same difference set (hence identical eta), but different gap-patterns.
    e1, e2 = eta_list([0, 1, 3], 7), eta_list([0, 2, 3], 7)
    p1, p2 = triple_patterns([0, 1, 3], 6), triple_patterns([0, 2, 3], 6)
    print(f"K-d eta [0,1,3]={e1} eta [0,2,3]={e2} patterns {sorted(p1)} vs {sorted(p2)}")
    # 10,262 in DEFECT-TRANSPORT.md counts all nonempty sets incl. 99 singletons;
    # this enumeration covers the 10,163 with >= 2 marks.
    assert total == 10163, total
    assert all(singer_rows[v][0] == 0 for v in SINGER), "Singer flux cost must be 0"
    assert all(singer_rows[v][2] == 1.0 for v in SINGER), "Singer short coverage must be 1"
    assert minW_fullcov[0] < 1.0, "full short coverage must coexist with small window defect"
    assert min_ratio[0] >= 2.0, f"bulk capacity ratio below 2: {min_ratio}"
    assert maxF_lowW / maxF >= 0.5, "flux cost must not detect bad windows"
    assert e1 == e2 and p1 != p2, "triple patterns must separate equal-eta sets"
    # K-e: exhaustive ownership inequalities (1,368 linear Sidon sets, N<=12).
    n_own_cases = ownership_checks()
    # K-e2: (e)-vs-(d) separation. Same endpoint-triple pattern [(5,1)], but
    # case 1 has a bulk-owned escaped seam distance (ledger [(1,0),(0,0)],
    # overlap 1) and case 2 has an unowned one (ledger [(0,0),(0,1)], overlap 0).
    assert endpoint_triple_patterns([0], [5, 6], 6) == [(5, 1)]
    assert ledger([0, 5, 6, 14], [0], [0], 1) == [(1, 0), (0, 0)]
    assert ledger([0, 5, 6, 13], [0], [1], 1) == [(0, 0), (0, 1)]
    assert len(overlap_triples([0], [14], [5, 6], 15)) == 1
    assert len(overlap_triples([0], [13], [5, 6], 15)) == 0
    print(f"K-e2 same-pattern [(5,1)]; ledgers [(1,0),(0,0)] vs [(0,0),(0,1)]; "
          f"overlap 1 vs 0; ownership strip cases={n_own_cases}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
