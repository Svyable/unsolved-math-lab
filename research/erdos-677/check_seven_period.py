"""Independent arithmetic controls for the exact period-60 reduction.

This is regression evidence only. The universal theorems are checked by Lean.
No search result below is a proof of the length-seven conjecture.
"""
from fractions import Fraction
from math import gcd, lcm, prod

TABLE = [
    12,48,72,240,60,144,24,48,180,240,24,144,
    12,240,360,48,12,144,120,240,36,48,24,720,
    60,48,72,48,60,720,24,48,36,240,120,144,
    12,48,360,240,12,144,24,240,180,48,24,144,
    60,240,72,48,12,720,120,48,36,48,120,720,
]
RATIOS = {
    Fraction(b, a) for a, b in [
        (5,6),(4,5),(3,4),(2,3),(3,5),(1,2),(5,12),(2,5),
        (1,3),(3,10),(4,15),(1,4),(1,5),(1,6),(3,20),(2,15),
        (1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
    ]
}

def require(condition, detail):
    if not condition:
        raise AssertionError(detail)

def block(k, n):
    return lcm(*range(n + 1, n + k + 1))

def correction(k, n):
    p = prod(range(n + 1, n + k + 1))
    q, r = divmod(p, block(k, n))
    require(r == 0, ("nonintegral", k, n))
    return q

def insertion_correction(k, n):
    value = result = 1
    for j in range(1, k + 1):
        result *= gcd(value, n + j)
        value = lcm(value, n + j)
    return result

def occupancy_correction_seven(n):
    result = 1
    for p in (2, 3, 5):
        exponent = 0
        q = p
        while q <= 6:
            count = (n + 7) // q - n // q
            exponent += max(count - 1, 0)
            q *= p
        result *= p ** exponent
    return result

def main():
    count = 0
    for r in range(60):
        for q in (0, 1, 2, 17, 1000):
            n = r + 60 * q
            d = correction(7, n)
            require(d == TABLE[r] == insertion_correction(7, n) ==
                    occupancy_correction_seven(n), ("correction", n, d))
            require(correction(7, n + 60) == d, ("period", n))
            count += 1
    ratios = {Fraction(v, u) for u in TABLE for v in TABLE if u < v}
    require(ratios == RATIOS and len(ratios) == 22, ("ratios", ratios))
    excluded = sum(v <= u for u in TABLE for v in TABLE)
    require(excluded == 1995, ("residue pairs", excluded))
    require([i for i, d in enumerate(TABLE) if d == 720] == [23, 29, 53, 59],
            "maximal residue classes")
    for n in (0, 1, 59, 60, 61, 100000):
        require(block(1, n) == n + 1 and correction(1, n) == 1, ("k=1", n))
    require(correction(7, 0) != correction(7, 7), "false period-seven control")
    require(block(7, 27) == block(7, 28), "overlap must be allowed")
    require(28 < 27 + 7, "overlap is not a disjoint collision")
    require(block(3, 4) == block(2, 13) == 210, "mixed 210")
    require(block(4, 3) == block(2, 19) == 420, "mixed 420")
    print(f"PASS: {count} independent correction controls; 22 ratios; "
          f"{excluded}/3600 nonincreasing residue pairs; boundary/falsifier controls")

if __name__ == "__main__":
    main()
