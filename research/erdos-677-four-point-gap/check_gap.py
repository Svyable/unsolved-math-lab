"""Exact arithmetic for the length-seven four-point gap note."""
from fractions import Fraction as Q
from math import comb, lcm, prod


def require(truth, detail):
    if not truth:
        raise ArithmeticError(detail)


def times(p, q):
    """Multiply in Q[u]/(u^4)."""
    return [sum(p[i] * q[k-i] for i in range(k+1)) for k in range(4)]


def check_jet(a):
    d = a*a-1
    f = [0, Q(-a, 2*d), Q(-5*a*a-1, 8*d*d),
         Q(a**4-20*a*a+1, 112*a*d**3)]
    fpow = [1, 0, 0, 0]
    g = [0, 0, 0, 0]
    for degree, scale in [(7, 1), (5, -14), (3, 49), (1, -36)]:
        poly = [comb(degree, j) * a**(degree-j) if j <= degree else 0
                for j in range(4)]
        poly[0] -= a**7
        g = [b + scale*c for b, c in zip(g, times(poly, fpow))]
        fpow = times(fpow, f)
    require(g == [0]*4, (a, g))


def main():
    values = set()
    for n in range(60):
        block = range(n+1, n+8)
        correction, rem = divmod(prod(block), lcm(*block))
        require(rem == 0, n)
        values.add(correction)
    require(values == {12, 24, 36, 48, 60, 72, 120, 144, 180, 240, 360, 720},
            sorted(values))
    ratios = {Q(a, b) for a in values for b in values if a > b}
    require(len(ratios) == 22 and max(ratios) == 60, sorted(ratios))
    for a in range(2, 31):
        check_jet(a)
    print("60 starts, 22 ratios, 29 exact interpolation checks passed")


if __name__ == "__main__":
    main()
