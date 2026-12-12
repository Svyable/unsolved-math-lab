"""Independent finite tests. Expected values use direct enumeration."""
from math import isqrt


def check(condition, context):
    if not condition:
        raise ValueError(context)


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def thin(j, t):
    return any(t % a == 0 and prime(t // a) for a in range(1, j + 1))


def square_tests(K):
    failures = set()
    blocks = widths = 0
    for k in range(8, K + 1):
        # Compute all differences by scanning coordinates, without factoring.
        diffs = {y*y - z*z for y in range(k+1) for z in range(y+1)}
        H = max(h for h in range(k+1) if 2*h+2 <= k and h*h+h <= 2*k)
        for r in range(2*k+1):
            blocks += 1
            absent = True
            obstruction = r % 4 == 2
            for j in range(H+1):
                t = k*k+r - (k-j)**2
                absent &= t not in diffs
                if j % 2 and obstruction:
                    obstruction = thin(j, t)
                widths += 1
                check(absent == obstruction, (k, r, j))
                if j == 3 and absent:
                    failures.add((k, r))
    points = set()
    for u in range(1, 4*K+1, 2):
        if not prime(u):
            continue
        for v in range(u+24, min(3*u-6, u+4*K-8)+1):
            if 2*u > v+7 or (v+2-3*u) % 8:
                continue
            if prime(v) or (v % 3 == 0 and prime(v//3)):
                k = (v+8-u)//4
                pair = (k, u+1-2*k)
                check(pair not in points, pair)
                points.add(pair)
    check(failures == points, failures ^ points)
    check({(16, 6), (19, 6)} <= failures, "prime times three")
    check(not thin(5, 125), "equal cutoff")
    print("square blocks:", blocks, "band tests:", widths, "polygon points:", len(points))


if __name__ == "__main__":
    square_tests(180)
