#!/usr/bin/env python3
"""Deterministic falsification controls for ClosedTriple.lean / FourNineteen.lean.

These finite controls are not the unbounded theorem or a Lean build certificate.
They check the exact scalar obstruction at nineteen, the first relaxation wall
at twenty, and arithmetic instances of the right-closed midpoint inventory.
All guards use require(), so python -O retains every check.
"""

import itertools
import json
import math


def require(condition, message):
    if not condition:
        raise AssertionError(message)


EXPECTED_PROFILES = [
    (4, 5, 4, 5),
    (4, 5, 5, 4),
    (4, 5, 6, 3),
    (5, 4, 5, 4),
    (5, 4, 6, 3),
]


def inventory_holds(s, a, b, c, i, j, e):
    """The six conclusions of the closed three-block inventory."""
    return (
        i + j == b
        and e <= a * c
        and 2 * s <= a * i + j * c + e
        and s <= a * i + e
        and s <= j * c + e
        and 4 * e <= min(a, c) * (a * c - e) + 6 * b
    )


def scalar_profiles():
    profiles = []
    for a in range(19):
        for b in range(19 - a):
            for c in range(19 - a - b):
                for d in range(19 - a - b - c):
                    if 19 <= a * b and 19 <= b * c and 18 <= c * d:
                        profiles.append((a, b, c, d))
    require(profiles == EXPECTED_PROFILES, ("profile census", profiles))
    shifted = [p for p in profiles if 18 <= (p[0] - 1) * p[1]]
    require(shifted == [], ("shifted cut survivor", shifted))
    closed = []
    for a, b, c, d in profiles:
        if c * d < 19:
            continue
        for i in range(b + 1):
            j = b - i
            for e in range(a * c + 1):
                if inventory_holds(19, a, b, c, i, j, e):
                    closed.append((a, b, c, d, i, j, e))
    require(closed == [], ("closed inventory survivor", closed))
    # This witness is a relaxation wall, never an arithmetic counterexample.
    a, b, c, d, i, j, e = wall = (4, 5, 6, 4, 2, 3, 14)
    require(a + b + c + d < 20, ("twenty cardinality", wall))
    require(min(a * b, b * c, c * d) >= 20, ("twenty cuts", wall))
    require(inventory_holds(20, a, b, c, i, j, e), ("twenty inventory", wall))
    return {
        "nineteen_profiles": profiles,
        "shifted_survivors": shifted,
        "closed_inventory_survivors": closed,
        "twenty_count_wall": wall,
    }


def carrier(strides, k, upper_inclusive):
    marks = set()
    for a in strides:
        marks.update(range((k // a + 1) * a, upper_inclusive + 1, a))
    return marks


def midpoint_inventory(strides, marks, n, k):
    left = {x for x in marks if x <= k + n}
    middle = {x for x in marks if k + n < x <= k + 2 * n}
    right = {x for x in marks if k + 2 * n < x <= k + 3 * n}
    i = sum(2 * x <= 2 * k + 3 * n for x in middle)
    j = len(middle) - i
    e = sum(
        (k + n - (k + n) % a + a) == (k + 2 * n - (k + 2 * n) % a)
        for a in strides
    )
    return (len(left), len(middle), len(right), i, j, e)


def check_arithmetic_inventory():
    checked = 0
    empty = 0
    shifted = 0
    for n in range(11):
        period = math.lcm(*range(1, n + 1))
        for k in range(min(period, 96)):
            for bits in itertools.product((False, True), repeat=n):
                strides = tuple(a for a in range(1, n + 1) if bits[a - 1])
                marks = carrier(strides, k, k + 4 * n - 1)
                # The third right endpoint is interior to the open 4N carrier.
                require(
                    carrier(strides, k, k + 3 * n) <= marks,
                    ("closed prefix hypothesis", n, k, strides),
                )
                witness = midpoint_inventory(strides, marks, n, k)
                require(
                    inventory_holds(len(strides), *witness),
                    ("arithmetic inventory", n, k, strides, witness),
                )
                checked += 1
                empty += not strides
                if n and n in strides and k % n == 0:
                    a, b, _c, _i, _j, _e = witness
                    require(
                        {k + n, k + 2 * n} <= marks,
                        ("exceptional endpoints", n, k, strides),
                    )
                    left_shifted = {x for x in marks if x <= k + n - 1}
                    middle_shifted = {
                        x for x in marks if k + n - 1 < x <= k + 2 * n - 1
                    }
                    require(
                        len(left_shifted) == a - 1 and len(middle_shifted) == b,
                        ("shifted endpoint swap", n, k, strides),
                    )
                    require(
                        len(strides) - 1 <= len(left_shifted) * len(middle_shifted),
                        ("shifted capacity", n, k, strides),
                    )
                    shifted += 1
    require(checked == 190331, ("instance census", checked))
    require(empty == 526, ("empty census", empty))
    require(shifted == 10915, ("endpoint census", shifted))
    return {
        "N_range": [0, 10],
        "k_range": "0 <= k < min(lcm(1..N), 96)",
        "all_stride_subsets": True,
        "inventory_instances": checked,
        "empty_instances": empty,
        "exceptional_endpoint_instances": shifted,
    }


def endpoint_negative_control():
    # N belongs to S and N divides k. The mark k+3N is essential.
    n, k, strides = 1, 0, (1,)
    right_closed = carrier(strides, k, k + 3 * n)
    wrong_open = carrier(strides, k, k + 3 * n - 1)
    require(k + 3 * n in right_closed, "closed endpoint absent")
    require(k + 3 * n not in wrong_open, "open endpoint unexpectedly present")
    good = midpoint_inventory(strides, right_closed, n, k)
    bad = midpoint_inventory(strides, wrong_open, n, k)
    require(inventory_holds(len(strides), *good), ("positive endpoint control", good))
    require(
        not inventory_holds(len(strides), *bad),
        ("wrong open-3N truncation escaped detection", bad),
    )
    return {
        "N": n,
        "k": k,
        "strides": strides,
        "right_closed_witness": good,
        "wrong_open_witness": bad,
        "wrong_open_3N_detected": True,
    }


def main():
    report = {
        "status": "all finite falsification controls passed",
        "proof_status": "finite replay is not an unbounded proof or Lean certification",
        "scalar": scalar_profiles(),
        "arithmetic": check_arithmetic_inventory(),
        "negative_control": endpoint_negative_control(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
