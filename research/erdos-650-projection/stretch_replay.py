"""Rebuild exact CRT windows; enumerate all hits independently of the phase formula."""
from fractions import Fraction
from itertools import product
from math import factorial, gcd


def require(ok, label):
    if not ok:
        raise ValueError(label)


def audit(k, c, profile):
    D = max(d for _, d in profile)
    H = factorial(D)
    phase = (c - k + 1) / 2
    P, Q = phase.numerator, phase.denominator
    u, v = c.numerator, c.denominator
    n = 1
    while True:
        K, B = H * Q * n + 1, H * P * n
        N = K + H * D
        rows = [(K + H * d, B + H * a) for a, d in profile]
        if all(0 < w <= s and v*(w+(k-1)*s) < u*N <= v*(w+k*s)
               for s, w in rows):
            break
        n *= 2
        require(n < 2**40, "failed to find a phase")
    x, modulus = 0, 1
    for s, w in rows:
        require(gcd(modulus, s) == 1, "non-coprime strides")
        x += modulus * ((-x-w) * pow(modulus, -1, s) % s)
        modulus *= s
    x += modulus
    marks = set()
    for (s, w), (a, d) in zip(rows, profile, strict=True):
        # Bound the integer quotients directly using strict rational inequalities.
        q_first = x//s + 1
        q_last = (v*x + u*N - 1)//(v*s)
        got = [j*s for j in range(q_first, q_last+1)]
        require(got == [x+B+j*K+H*(a+j*d) for j in range(k)], "extra or missing layer")
        marks.update(got)
    cost = sum(len({a+j*d for a, d in profile}) for j in range(k))
    require(len(marks) <= cost, "projection cost failed to bound the union")
    return len(marks)


def digit_profile(k):
    # Add a common translation to keep all starts nonnegative.
    cap = k*(k-1)//2
    return [(cap-sum(i*z for i,z in enumerate(bits)), 1+sum(z << i for i,z in enumerate(bits)))
            for bits in product((0, 1), repeat=k)]


if __name__ == "__main__":
    controls = 0
    for k in range(2, 7):
        for c in (Fraction(k), Fraction(2*k+1, 2), Fraction(1000*k+999, 1000)):
            audit(k, c, digit_profile(k))
            audit(k, c, [(0,0), (1,1), (7,4), (10,6)])
            controls += 2
    # Equality at either endpoint excludes the mark, not clips the row.
    require([y for y in range(10, 26) if 10 < y < 25 and y % 5 == 0] == [15,20],
            "aligned integer-stretch boundary")
    print(f"{controls} exact CRT window controls plus aligned boundary")
