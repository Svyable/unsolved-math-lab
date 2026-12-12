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


def terms(q, stop):
    found = set()
    y = 1
    while y < stop:
        w = y
        while w < stop:
            found.add(w)
            w *= 2
        y *= q
    return sorted(found)


def snug_tests():
    bands = sums = 0
    for q in (3, 5, 7, 9, 15):
        for u in [*range(1, 257), 511, 512, 513, 1000, 4096, 8192]:
            xs = terms(q, 4*u)
            minima = [x for x in xs if u <= x < 2*u]
            L = 0
            while q**(L+1) < 2*u:
                L += 1
            check(len(minima) == L+1, (q, u, minima))
            seen = set()
            for m in minima:
                # Direct enumeration in the actual shifted window.
                totals = [m]
                for w in xs:
                    if m < w < 2*m:
                        totals += [v+w for v in totals]
                check(len(set(totals)) == len(totals), (q, u, m, "fixed"))
                check(seen.isdisjoint(totals), (q, u, m, "cross"))
                seen.update(totals)
            extra = sum(q**(L+1) < 2*m for m in minima)
            check(len(seen) == (L+1+extra)*2**L, (q, u, len(seen), extra))
            check(sum(v <= 4*u*(L+1) for v in seen) >= (L+1)*2**L, (q, u))
            bands += 1
            sums += len(seen)
    check(sum([2, 3, 4]) == sum([3, 6]), "closed endpoints")
    print("snug bands:", bands, "sum incidences:", sums)


def count_tests():
    # Count all representations up to a cutoff by their actual minima.
    # Test the shell decoder on the same sets without using its output as data.
    from bisect import bisect_right

    limit = 4*3**8*9
    xs = terms(3, limit+1)
    support = set()
    decoded = 0
    for m in xs:
        U = 1
        while U*3 <= m:
            U *= 3
        window = [x for x in xs if m <= x < 2*m]
        normalized = [4*x if x < 2*U else 2*x if x < 4*U else x for x in window]
        check(all(4*U <= z < 8*U for z in normalized), (U, m))
        check(len(normalized) == len(set(normalized)), ("normalized", m))
        check(m in (normalized[0]//4, normalized[0]//2), ("mark", m))
        inverse = [z//4 if 4*m <= z else z//2 if 2*m <= z else z for z in normalized]
        check(inverse == window, ("recover", m))
        decoded += len(window)
        sums = [m]
        for x in window[1:]:
            sums += [x+s for s in sums if x+s <= limit]
        support.update(sums)
    values = sorted(support)
    check(values[0] == 1 and 0 not in support, "empty sum")
    sizes = []
    for j in range(9):
        lo, hi = 4*3**j*(j+1), 4*3**(j+1)*(j+2)
        mass = (j+1)*2**j
        n = bisect_right(values, lo)
        sizes.append(n)
        check(mass <= n <= 104*mass, ("two-sided", j, n))
        for x in range(lo, min(hi, limit+1)):
            check(mass <= bisect_right(values, x) <= 416*mass, ("cutoff", x))
    print("decoded terms:", decoded, "cutoffs:", limit-3, "counts:", sizes)


if __name__ == "__main__":
    square_tests(180)
    snug_tests()
    count_tests()
