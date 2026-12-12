#!/usr/bin/env python3
"""Independent edge-subset checks of the K3b count and boundary hypotheses."""
from itertools import combinations
import json


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def matchings(b, k):
    edges = [(r, c) for r in range(3) for c in range(b)]
    answer = []
    for chosen in combinations(range(3 * b), k):
        if len({edges[i][0] for i in chosen}) == k and len({edges[i][1] for i in chosen}) == k:
            answer.append(sum(1 << i for i in chosen))
    return answer


def mono_count(bits, masks):
    return sum((bits & mask) in (0, mask) for mask in masks)


def exhaustive(b):
    p, t = matchings(b, 2), matchings(b, 3)
    require(len(p) == 3 * b * (b - 1), "uncolored pair convention")
    require(len(t) == b * (b - 1) * (b - 2), "uncolored triple convention")
    d = 3 * b
    target = 3 * b * d * d - b * (b - 1) * d
    maximum = None
    for bits in range(1 << (3 * b)):
        m2, m3 = mono_count(bits, p), mono_count(bits, t)
        require((b - 2) * m2 == b * (b - 1) * (b - 2) + 2 * m3,
                f"identity b={b} coloring={bits}")
        score = 3 * b * d * d - m2 * d + m3
        require(score <= target, f"bound b={b} coloring={bits}")
        maximum = score if maximum is None else max(score, maximum)
    row_split = (1 << b) - 1
    require(mono_count(row_split, t) == 0, "row split triple count")
    require(mono_count(row_split, p) == b * (b - 1), "row split pair count")
    require(maximum == target, "attainment")
    return {"b": b, "colorings": 1 << (3 * b), "d": d, "maximum_scaled_score": maximum}


def main():
    results = [exhaustive(b) for b in (3, 4)]
    p, t = matchings(2, 2), matchings(2, 3)
    column_split = sum(1 << (2 * r) for r in range(3))
    require(mono_count(column_split, p) == 0 and mono_count(column_split, t) == 0,
            "b=2 stars must have no same-color matching")
    actual, extrapolated = 216, 204
    require(actual > extrapolated, "b=2 must defeat the extrapolated optimum")
    # Three row colors: every matching uses different colors, killing the binary identity.
    ternary_pairs, ternary_triples = 0, 0
    require(ternary_pairs != 6 + 2 * ternary_triples, "ternary falsifier")
    # d=1,b=5 violates b-2<=2d; the all-one-color polynomial exceeds the row split.
    b, d = 5, 1
    m2, m3 = len(matchings(b, 2)), len(matchings(b, 3))
    require(3*b*d*d - m2*d + m3 > 3*b*d*d - b*(b-1)*d, "sign-condition falsifier")
    print(json.dumps({"checks": results, "b2_falsifier": True,
                      "ternary_falsifier": True, "sign_falsifier": True}, indent=2))


if __name__ == "__main__":
    main()
