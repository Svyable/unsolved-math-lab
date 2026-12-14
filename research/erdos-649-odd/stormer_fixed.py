"""Exact Størmer–Lehmer enumeration for #649, q=3.
The classical completeness bound is explained in Fixed31.md.
Standard library only; no floating-point or assert-dependent checks.
"""
from math import isqrt
import argparse
import json

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
KNOWN_COUNTS = (1, 4, 10, 23, 40, 68, 108, 167, 241, 345, 482, 653, 869)
LIMIT31 = 1611308700
BLOCKERS = ((1, 6, 47), (2, 12, 47), (6, 6, 43), (7, 12, 2194337),
            (11, 6, 2833), (16, 6, 223), (21, 6, 1151))

def require(ok, message):
    if not ok:
        raise ArithmeticError(message)

def fundamental(D):
    a0 = isqrt(D)
    require(a0*a0 != D, ('square', D))
    m, den, a = 0, 1, a0
    x0, x, y0, y, j = 0, 1, 1, 0, 0
    while True:
        x0, x, y0, y = x, a*x+x0, y, a*y+y0
        m = den*a-m
        den = (D-m*m)//den
        a = (a0+m)//den
        j += 1
        if den == 1 and j % 2 == 0:
            require(x*x-D*y*y == 1, ('norm', D, j))
            return x, y, j

def strip(n, primes):
    require(n > 0, ('strip', n))
    maxp = 1
    for p in primes:
        if n % p == 0:
            maxp = p
            while n % p == 0:
                n //= p
    return n, maxp

def enumerate_pairs(primes):
    ds = [1]
    for p in primes:
        ds += [p*d for d in ds]
    require(len(ds) == len(set(ds)) == 2**len(primes), 'squarefree coverage')
    pairs = set()
    checked = skipped = iterations = survivor = maxbit = 0
    bound = max(12, (primes[-1]+1)//2)
    for D in sorted(ds)[1:]:
        x1, y1, j = fundamental(D)
        iterations += j
        maxbit = max(maxbit, x1.bit_length())
        if strip(y1, primes)[0] != 1:
            skipped += 1
            continue
        survivor += 1
        x, y = 1, 0
        for k in range(1, bound+1):
            x, y = x*x1+D*y*y1, x*y1+y*x1
            checked += 1
            if x % 2 == 0:
                continue
            n = (x-1)//2
            if n > 0 and strip(n, primes)[0] == 1 and strip(n+1, primes)[0] == 1:
                require(x*x-D*y*y == 1, ('candidate norm', D, k))
                pairs.add(n)
    return sorted(pairs), dict(squarefree_classes=len(ds)-1, skipped_fundamental_y=skipped,
        retained_classes=survivor, checked_powers=checked, cf_iterations=iterations,
        max_fundamental_x_bits=maxbit, exponent_bound=bound)

def bounded_certificate():
    require(2**31 > LIMIT31 and 3**20 > LIMIT31, 'finite exponent bounds')
    seen = []
    for a in range(31):
        for b in range(1,20):
            x = 2**a*3**b
            if x <= LIMIT31 and (x-1) % 31 == 0:
                seen.append((a,b))
    require(seen == [(a,b) for a,b,r in BLOCKERS], ('complete bounded table', seen))
    for a,b,r in BLOCKERS:
        require(r > 1 and (2**a*3**b-1) % r == 0, ('blocker', a,b,r))
        require(all(r%d for d in range(2,32)), ('small factor', r))
    return len(seen)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-prime', type=int, choices=(31,41), default=31)
    args = parser.parse_args()
    primes = tuple(p for p in PRIMES if p <= args.max_prime)
    pairs, stats = enumerate_pairs(primes)
    counts = {p:sum(strip(n,primes)[1]<=p and strip(n+1,primes)[1]<=p for n in pairs) for p in primes}
    require(tuple(counts.values()) == KNOWN_COUNTS[:len(primes)], ('known counts', counts))
    sub31 = [n for n in pairs if strip(n,primes)[1]<=31 and strip(n+1,primes)[1]<=31]
    require(sub31[-1]+1 == LIMIT31, ('31-smooth max',sub31[-1]+1))
    hits = [(n,n+1,strip(n,primes)[1]) for n in pairs if strip(n+1,primes)[1]==3]
    missing = [p for p in primes if all(h[2]!=p for h in hits)]
    require(missing == [3,31], ('missing targets',missing))
    print(json.dumps(dict(stats=stats,counts=counts,mixed_hits=hits,missing=missing,
        largest_pair=[pairs[-1],pairs[-1]+1],bounded_certificate_rows=bounded_certificate()),sort_keys=True))

if __name__ == '__main__':
    main()
