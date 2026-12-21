"""Exact cell and branch counts for the two rank-three candidates."""
from collections import Counter
from check import data, parity, span

GROUPS = ((21, 42, 64), (21, 42, 79))
EXPECTED = ((36, 22, 0, {2: 100}), (196, 2, 160, {2: 20}))


def components(vertices, adjacency):
    unseen = set(vertices)
    count = 0
    while unseen:
        count += 1
        queue = [unseen.pop()]
        for v in queue:
            found = unseen & adjacency[v]
            unseen -= found
            queue.extend(found)
    return count


def report(basis):
    colors, adj, edges, tet = data()
    triangles = [(i, j, k) for i, j in edges for k in adj[i] & adj[j] if k > j]
    faces = [[()], [(i,) for i in range(120)], edges, triangles, tet]
    group = span(basis)
    cells, fixed_euler = [], dict.fromkeys(group, 0)
    isolated = 0
    vertex_stabilizers = Counter()
    for d, layer in enumerate(faces):
        count = 0
        for t in layer:
            c = [colors[i] for i in t]
            stab = group & span(c)
            n = 2 ** (7 - d)
            orbit_count, rem = divmod(n * len(stab), len(group))
            assert rem == 0
            count += orbit_count
            for h in stab:
                fixed_euler[h] += (-1) ** d * n
            if d == 4:
                vertex_stabilizers[len(stab)] += 1
                assert len(stab) <= 2
                if len(stab) == 2 and (c[0] ^ c[1] ^ c[2] ^ c[3]) in stab:
                    isolated += orbit_count
        cells.append(count)
    euler = sum((-1) ** d * n for d, n in enumerate(cells))
    assert sum(fixed_euler.values()) == 8 * euler
    assert fixed_euler[0] == 1088
    b1 = sum(
        components((i for i, x in enumerate(colors) if parity(x & c)), adj) - 1
        for c in range(1, 128) if all(not parity(c & h) for h in basis)
    )
    genera = Counter()
    for i, j in edges:
        f = colors[i] ^ colors[j]
        if f not in group:
            continue
        signed = span([colors[i], colors[j]] + [128 | colors[k] for k in adj[i] & adj[j]])
        assert not any((128 | h) in signed for h in group)
        s = {x & 127 for x in signed}
        h_s = len(group & s)
        n_components, rem = divmod(16 * h_s, len(s))
        assert rem == 0
        pentagons, rem = divmod(len(s), 2 * h_s)
        assert rem == 0 and pentagons % 8 == 0
        genera[1 + pentagons // 8] += n_components
    assert euler * 8 == 1088 + 4 * isolated - 4 * sum((g - 1) * n for g, n in genera.items()) * 2
    print(f"{basis}: cells={cells}, vertex stabilizers={dict(vertex_stabilizers)}")
    return euler, b1, isolated, dict(genera)


if __name__ == "__main__":
    for basis, expected in zip(GROUPS, EXPECTED, strict=True):
        got = report(basis)
        assert got == expected, got
        print(f"chi, b1, isolated orbits, branch genus counts = {got}")
