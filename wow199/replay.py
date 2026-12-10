#!/usr/bin/env python3
"""Run: python3 replay.py /path/to/nauty/geng (standard library only)."""
import subprocess
import sys



def submasks(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def decode(raw):
    data = [x - 63 for x in raw.strip()]
    n = data[0]
    edges = ((i, j) for j in range(n) for i in range(j))
    bits = ((x >> k) & 1 for x in data[1:] for k in range(5, -1, -1))
    adj = [0] * n
    for (i, j), bit in zip(edges, bits):
        if bit:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return adj


def components(adj, mask):
    while mask:
        group = front = mask & -mask
        while front:
            pending = 0
            for i in vertices(front):
                pending |= adj[i]
            front = pending & mask & ~group
            group |= front
        yield group
        mask ^= group


def path_cover(adj):
    # ends[S] records every feasible terminal vertex of a Hamiltonian path on S.
    full = (1 << len(adj)) - 1
    ends = [0] * (full + 1)
    covers = [0] * (full + 1)
    for s in range(1, full + 1):
        for v in vertices(s):
            b = 1 << v
            if s == b or ends[s ^ b] & adj[v]:
                ends[s] |= b
        if ends[s]:
            covers[s] = 1
        else:
            first = s & -s
            covers[s] = 1 + min(covers[s ^ p] for p in submasks(s)
                                if p & first and ends[p])
    return covers[full]


def metrics(adj):
    full = (1 << len(adj)) - 1
    tree = 1
    k = len(adj) - 1
    for x in range(1, full):
        n = x.bit_count()
        if n > tree and sum((adj[i] & x).bit_count() for i in vertices(x)) == 2*(n-1):
            if len(list(components(adj, x))) == 1:
                tree = n
        if len(adj)-n < k and len(list(components(adj, x))) >= 2:
            k = len(adj)-n
    if sum(a.bit_count() for a in adj) == 2 * (len(adj)-1):
        tree = len(adj)  # input is connected
    return tree, k


def check(adj):
    full = (1 << len(adj)) - 1
    t, k = metrics(adj)
    com = [full ^ a ^ (1 << i) for i, a in enumerate(adj)]
    parts = list(components(com, full))
    joined = len(parts) >= 2 and all(x.bit_count() == 1 or
                                    len(list(components(adj, x))) >= 2 for x in parts)
    if joined:
        assert k == len(adj) - max(x.bit_count() for x in parts)
        assert path_cover(adj) <= max(1, t-1-k)
    cuts = bad = 0
    for s in submasks(full):
        if not all((s & ~adj[i]).bit_count() == 1 for i in vertices(s)):
            continue
        comps = list(components(adj, full ^ s))
        if len(comps) < 2:
            continue
        cuts += 1
        if len(comps) >= s.bit_count() + 2:
            bad += 1
            assert t >= k + 3
    return joined, cuts, bad


def main(geng):
    counts = [0, 0, 0, 0]
    for n in range(2, 9):
        output = subprocess.check_output([geng, "-cq", str(n)])
        for row in output.splitlines():
            joined, cuts, bad = check(decode(row))
            counts[0] += 1
            counts[1] += joined
            counts[2] += cuts
            counts[3] += bad
    assert counts[0] == 12112
    for k in range(1, 6):
        for m in range(2, 8):
            a = [(1 << (k + m)) - 1 - (1 << i) if i < k else (1 << k)-1
                 for i in range(k+m)]
            assert metrics(a) == (m+1, k)
            assert path_cover(a) == max(1, m-k)
    print(f"Connected graphs: {counts[0]}; join subclass: {counts[1]}; "
          f"clique cuts: {counts[2]}; deficient clique cuts: {counts[3]}; sharp-family checks: 30")


if __name__ == "__main__":
    main(sys.argv[1])
