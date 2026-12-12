"""Independent replay of the periodic-correction arithmetic and controls.

This checks the certified reduction's finite table. It is not an unbounded
collision search and is not the source of Lean's all-input period theorem.
"""
from fractions import Fraction
from math import gcd, lcm, prod


def require(test, message):
    if not test:
        raise RuntimeError(message)


def block(k, n):
    return lcm(*range(n + 1, n + k + 1))


def correction(k, n):
    accumulator = 1
    result = 1
    for i in range(k):
        term = n + 1 + i
        result *= gcd(accumulator, term)
        accumulator = lcm(accumulator, term)
    return result


EXPECTED = [
    12, 48, 72, 240, 60, 144, 24, 48, 180, 240, 24, 144,
    12, 240, 360, 48, 12, 144, 120, 240, 36, 48, 24, 720,
    60, 48, 72, 48, 60, 720, 24, 48, 36, 240, 120, 144,
    12, 48, 360, 240, 12, 144, 24, 240, 180, 48, 24, 144,
    60, 240, 72, 48, 12, 720, 120, 48, 36, 48, 120, 720,
]
RATIOS = [
    Fraction(6, 5), Fraction(5, 4), Fraction(4, 3), Fraction(3, 2),
    Fraction(5, 3), Fraction(2), Fraction(12, 5), Fraction(5, 2),
    Fraction(3), Fraction(10, 3), Fraction(15, 4), Fraction(4),
    Fraction(5), Fraction(6), Fraction(20, 3), Fraction(15, 2),
    Fraction(10), Fraction(12), Fraction(15), Fraction(20),
    Fraction(30), Fraction(60),
]


def run():
    table = [correction(7, r) for r in range(60)]
    require(table == EXPECTED, "60-residue correction table changed")
    for r in range(60):
        for t in [0, 1, 17, 1009, 10**9, 10**30]:
            n = r + 60 * t
            direct = prod(range(n + 1, n + 8)) // block(7, n)
            require(correction(7, n) == direct == EXPECTED[r],
                    f"correction mismatch at residue {r}, multiplier {t}")
    survivors = [(r, s) for r in range(60) for s in range(60)
                 if table[r] < table[s]]
    require(len(survivors) == 1605, "unexpected residue survivor count")
    require(3600 - len(survivors) == 1995, "unexpected residue cut count")
    ratios = sorted({Fraction(table[s], table[r]) for r, s in survivors})
    require(ratios == RATIOS, "primitive ratio list changed")
    require([r for r in range(60) if table[r] == 720] == [23, 29, 53, 59],
            "maximal correction residue classes changed")
    require([r for r in range(60) if table[r] == 12] == [0, 12, 16, 36, 40, 52],
            "minimal correction residue classes changed")

    require(block(7, 27) == block(7, 28), "known overlapping equality lost")
    require(correction(7, 27) < correction(7, 28),
            "overlapping equality incorrectly killed by defect test")
    require(block(7, 0) == 420, "n=0 boundary changed")
    require(block(1, 0) == 1 and correction(1, 0) == 1, "length-one boundary")
    require(correction(7, 0) != correction(7, 7), "false period seven survived")
    require(correction(7, 0) != correction(7, 30), "false period thirty survived")
    require(block(3, 4) > block(3, 5), "monotonicity falsifier changed")
    require(block(3, 4) == block(2, 13) == 210, "mixed-length 210 control")
    require(block(4, 3) == block(2, 19) == 420, "mixed-length 420 control")
    require(block(3, 4) != block(3, 13), "mixed-length equality leaked")
    mutated = table.copy()
    mutated[23] -= 1
    require(mutated != EXPECTED, "correction mutation was undetected")
    print("PASS: 360 exact correction checks, 1995 residue cuts, 1605 survivors, "
          "22 primitive ratio tails; overlapping, period, mixed-length and mutation controls")


if __name__ == "__main__":
    run()
