#!/usr/bin/env python3
"""Independent finite checks for the quasi-Sidon blocks.

This script checks examples and the documented falsifiers. The Lean modules carry
the general proofs. Exhaustive subset search is not claimed.
"""
import itertools
import json
import math


def addresses(p):
    return [2 * p * i + (i * i) % p for i in range(p)]


def is_sidon(values):
    values = sorted(values)
    sums = [x + y for i, x in enumerate(values) for y in values[i:]]
    return len(sums) == len(set(sums))


def construct(b, steps, k):
    q = 4 * k * k + 1
    blocks = [[1 + q * a + j * step for j in range(k)]
              for a, step in zip(b, steps)]
    values = [x for block in blocks for x in block]
    assert len(values) == len(set(values))
    cross = [x + y for i, j in itertools.combinations(range(len(b)), 2)
             for x in blocks[i] for y in blocks[j]]
    sums = {x + y for x in values for y in values}
    return q, blocks, values, cross, sums


def run():
    # General explicit step certificates, tested at small t without expanding
    # the enormous progression lengths.
    for t in range(1, 9):
        m = math.factorial(t)
        k = m * t + 1
        steps = [m * (t + i) + 1 for i in range(t)]
        assert all(k <= step <= 2 * k for step in steps)
        assert all(math.gcd(x, y) == 1 for x, y in itertools.combinations(steps, 2))

    for p in [3, 5, 7, 11, 13, 17, 19]:
        b = addresses(p)
        assert is_sidon(b)
        assert max(b) < 2 * p * p

    # First member of the prime-indexed family. All 57 points and all pair sums
    # are constructed explicitly.
    p = 3
    m = math.factorial(p)
    k = m * p + 1
    steps = [m * (p + i) + 1 for i in range(p)]
    q, blocks, values, cross, sums = construct(addresses(p), steps, k)
    assert len(values) == 57
    assert max(values) == 19344
    assert len(cross) == len(set(cross)) == 1083
    assert len(sums) == 1194
    assert len(sums) == math.comb(p, 2) * k * k + p * (2 * k - 1)
    assert (p - 1) * len(values) ** 2 <= 2 * p * len(sums)
    assert max(values) <= 13 * len(values) ** 2

    # A matching 18-point Sidon core. The certified upper bound is 18; the
    # witness verifies sharpness of this finite example, without subset search.
    local_core = [0, 1, 4, 10, 12, 17]
    core = [block[j] for block in blocks for j in local_core]
    assert len(core) == 18 and is_sidon(core)
    assert p * len(core) < len(values)

    # The independently specified 48-point demo from the base module.
    q48, blocks48, values48, cross48, sums48 = construct(
        [0, 1, 4, 10], [13, 17, 19, 23], 12)
    assert len(values48) == 48 and max(values48) == 6024
    assert len(cross48) == len(set(cross48)) == 864
    assert len(sums48) == 956
    core48 = [block[j] for block in blocks48 for j in [0, 1, 4, 9, 11]]
    assert len(core48) == 20 and is_sidon(core48)

    # Kill case 1: missing pairwise coprimality. Both canonical cross pairs are
    # from blocks 0 and 2 but use different local coordinates.
    bad_q, bad_blocks, _, _, _ = construct([0, 7, 13], [4, 5, 6], 4)
    assert math.gcd(4, 6) == 2
    left = [bad_blocks[0][3], bad_blocks[2][0]]
    right = [bad_blocks[0][0], bad_blocks[2][2]]
    assert left == [13, 846] and right == [1, 858]
    assert sum(left) == sum(right) == 859

    # Kill case 2: composite modulus. The parabola addresses cease to be Sidon.
    b9 = addresses(9)
    assert b9[0] + b9[6] == b9[3] + b9[3] == 108
    assert not is_sidon(b9)

    return {
        "prime_family_p3": {
            "length": k, "scale": q, "addresses": addresses(p), "steps": steps,
            "points": len(values), "largest_point": max(values),
            "distinct_cross_sums": len(set(cross)), "distinct_all_sums": len(sums),
            "sidon_core_witness": len(core),
        },
        "demo_48": {
            "points": len(values48), "largest_point": max(values48),
            "distinct_cross_sums": len(set(cross48)), "distinct_all_sums": len(sums48),
            "sidon_core_witness": len(core48),
        },
        "falsifiers": {
            "non_coprime_steps": {"left": left, "right": right, "sum": 859},
            "composite_addresses": {"modulus": 9, "left_indices": [0, 6],
                                    "right_indices": [3, 3], "sum": 108},
        },
        "scope": "finite examples and falsifiers; general results are in Lean",
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
