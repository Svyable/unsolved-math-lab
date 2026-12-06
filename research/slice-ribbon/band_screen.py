"""Bounded oriented ribbon-band search; replay with SnapPy 3.3.2/Spherogram 2.4.1."""
from collections import Counter
from importlib.metadata import version
import argparse
import json
from pathlib import Path

import snappy
from spherogram.links.bands.core import banded_links, normalize_crossing_labels


def components(link):
    return len(link.link_components) + link.unlinked_unknot_components


def linking_zero(link):
    return not any(v for row in link.linking_matrix() for v in row)


def fox_nullity(link, p):
    """Nullity of the exact Fox coloring matrix over F_p, including free circles."""
    if not link.crossings:
        return components(link)
    parent = {(c, j): (c, j) for c in link.crossings for j in range(4)}

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def merge(a, b):
        parent[root(a)] = root(b)

    for c in link.crossings:
        for j, other in enumerate(c.adjacent):
            merge((c, j), other)
        merge((c, 1), (c, 3))
    roots = dict.fromkeys(root(x) for x in parent)
    arcs = {x: i for i, x in enumerate(roots)}
    indices = {x: arcs[root(x)] for x in parent}
    pivots = {}
    for c in link.crossings:
        row = [0] * len(arcs)
        for j, a in ((0, 1), (2, 1), (1, -2)):
            row[indices[c, j]] += a
        for i, x in enumerate(row):
            x %= p
            if not x:
                continue
            if i in pivots:
                row[i:] = [(a - x*b) % p for a, b in zip(row[i:], pivots[i])]
            else:
                pivots[i] = [a * pow(x, -1, p) % p for a in row[i:]]
                break
    return len(arcs) - len(pivots) + link.unlinked_unknot_components


def candidates(link, paths, encounters, twists):
    normalize_crossing_labels(link)
    return banded_links(link, max_twists=twists, max_band_len=encounters + 2, paths=paths)


def scan(link, paths, encounters, twists, second_budget):
    counts, hits, second_hits = Counter(), [], []
    pool = []
    for out, spec in candidates(link, paths, encounters, twists):
        counts['first_bands'] += 1
        assert components(out) == 2
        if not linking_zero(out):
            counts['first_nonzero_linking'] += 1
            continue
        out.simplify('basic')
        assert components(out) == 2
        if not out.crossings:
            hits.append(spec)
            continue
        if second_budget:
            pool.append((len(out.crossings), spec, out))
        for p in (3, 5, 7, 11, 13):
            if fox_nullity(out, p) != 2:
                counts[f'first_fox_reject_{p}'] += 1
                break
        else:
            counts['first_inconclusive'] += 1
    seen = set()
    for _, spec, out in sorted(pool, key=lambda item: item[:2]):
        key = (tuple(out.PD_code()), out.unlinked_unknot_components)
        if key in seen:
            continue
        if len(seen) >= second_budget:
            break
        seen.add(key)
        counts['second_seeds'] += 1
        for end, spec2 in candidates(out, 'shortest', 2, 2):
            counts['second_bands'] += 1
            # add_one_band does not carry pre-existing crossingless circles.
            extras = out.unlinked_unknot_components
            assert components(end) + extras == 3
            if not linking_zero(end):
                counts['second_nonzero_linking'] += 1
                continue
            end.simplify('basic')
            assert components(end) + extras == 3
            if not end.crossings:
                second_hits.append((spec, spec2))
            else:
                counts['second_inconclusive'] += 1
    return {'counts': dict(counts), 'one_band_unlinks': hits, 'two_band_unlinks': second_hits}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('fixture', type=Path)
    parser.add_argument('--paths', choices=['shortest', 'simple'], default='simple')
    parser.add_argument('--encounters', type=int, default=5)
    parser.add_argument('--twists', type=int, default=2)
    parser.add_argument('--second-budget', type=int, default=20)
    args = parser.parse_args()
    assert (version('snappy'), version('spherogram')) == ('3.3.2', '2.4.1')
    control = snappy.Link('K6a3')
    normalize_crossing_labels(control)
    unlink = control.add_band('1201_0_1')
    unlink.simplify('global')
    assert not unlink.crossings and components(unlink) == 2
    assert fox_nullity(unlink, 3) == 2
    trefoil = snappy.Link('3_1')
    assert [fox_nullity(trefoil, p) for p in (3, 5)] == [2, 1]
    fixture = json.loads(args.fixture.read_text())
    print(json.dumps({'fixture': fixture['knot'], 'paths': args.paths,
                      'encounters': args.encounters, 'twists': args.twists,
                      'second_budget': args.second_budget,
                      **scan(snappy.Link(fixture['pd']), args.paths, args.encounters,
                             args.twists, args.second_budget)}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
