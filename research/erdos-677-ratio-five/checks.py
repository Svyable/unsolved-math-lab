"""Independent integer controls. All proofs live in the Lean modules."""
import ast
import math
from pathlib import Path


def require(ok, info):
    if not ok:
        raise ArithmeticError(info)


def block(n):
    vals = range(n + 1, n + 8)
    product = math.prod(vals)
    multiple = math.lcm(*vals)
    return product, multiple, product // multiple


def check_coefficients():
    # Use just the 33 coefficients. Reduce T^6 L first by the monic septic
    # in y, then by (x^2-4)^6. This does not use the Lean witnesses H or J.
    src = Path('FiveAux.lean').read_text()
    rows = ast.literal_eval(src.split('def terms :', 1)[1].split(':=', 1)[1].split('def H', 1)[0].strip())
    require(len(rows) == 33 and all(i+j <= 11 for _, i, j in rows), 'degree')
    require(64*sum(abs(c)*2**j for c, i, j in rows) <= 10**22, 'weight')

    def value(x, y):
        return sum(c*x**i*y**j for c, i, j in rows)

    for x in (0, 1, 4):
        for y in (2, 3):
            require(value(x, y) % 5 != 0, (x, y))
    require(value(2, 1) == 0, 'residue perturbation')
    z6 = {2*i: math.comb(6, i)*(-4)**(6-i) for i in range(7)}
    f = {7: 1, 5: -14, 3: 49, 1: -36}
    poly = {}

    def add(i, j, c):
        poly[i, j] = poly.get((i, j), 0) + c

    for c, i, j in rows:
        for e, v in z6.items():
            add(i, j+e, c*v)
    for j in range(18, 6, -1):
        for (i, d), c in list(poly.items()):
            if d == j and c:
                for e, v in f.items():
                    add(i, j-7+e, -c*v)
                    add(i+e, j-7, 5*c*v)
    for i in range(max(x for x, _ in poly), 11, -1):
        for j in range(7):
            c = poly.get((i, j), 0)
            if c:
                for e, v in z6.items():
                    add(i-12+e, j, -c*v)
    require(not any(poly.values()), 'nonzero remainder')
    print('33 coefficients, zero bivariate remainder, all six mod-5 tests passed')


def decode(q):
    # Start near the root and correct the seventh power exactly.
    p = 15838196*q // 10**7
    while p**7 > 25*q**7:
        p -= 1
    while (p+1)**7 <= 25*q**7:
        p += 1
    g = 1 + math.isqrt(42*(25*q**5-p**5)//(25*q**7-p**7))
    return p, g, max(0, math.isqrt(g*q+4)-4), max(0, math.isqrt(g*p+4)-4)


def check_blocks():
    count = 0
    for n in range(60):
        a, b, c = block(n)
        for r in range(60):
            m = r if r >= n+7 else r+120
            d, e, f = block(m)
            require(f == block(r)[2], (n, r, m))
            require((e == b) == (d*c == a*f), (n, m))
            if f == 5*c:
                count += 1
                require((n+4) % 5 in (0, 1, 4) and (m+4) % 5 in (2, 3), (n, m))
    require(count == 180, count)
    print('3600 residue pairs including 180 ratio-five pairs')
    require(decode(12) == (19, 10, 7, 9), 'scale rounding')
    require(decode(140) == (221, 1, 8, 11), 'square trap')
    require(140+4 == 12**2 and 221+4 == 15**2 and 11 < 8+7, 'overlap')
    require(block(5)[2]*5 == block(23)[2] and block(5)[1] != block(23)[1], 'ratio alone')
    require(math.lcm(5, 6, 7) == math.lcm(14, 15) == 210, 'mixed 210')
    require(math.lcm(4, 5, 6, 7) == math.lcm(20, 21) == 420, 'mixed 420')
    print('rounding, overlap, correction-only and mixed-length controls passed')



def verify_split():
    # Regenerate every cut without trusting the table.
    src = Path('FiveSmall.lean').read_text()
    cuts = ast.literal_eval(src.split('private def cuts : List Nat :=', 1)[1].split('theorem smallBlocks', 1)[0].strip())
    require(len(cuts) == 1200, 'cut count')
    j = 0
    for n, cut in enumerate(cuts):
        target = 5 * block(n)[0]
        while block(j+1)[0] < target:
            j += 1
        require(j == cut and block(j)[0] < target < block(j+1)[0], n)
    for c, d, limit in [(10488621994078, 6622358970695, 210000000000),
                        (147924, 93397, 30000)]:
        delta = c**7 - 25*d**7
        require(0 < 2*delta*limit <= d**6, 'upper bound')
        require(2*delta*(1+d**6//(2*delta)) > d**6, 'perturbed endpoint')
    require(math.lcm(3, 4) == 12 and 3 % 12 and 4 % 12, 'split control')
    print('1200 strict brackets, two exact upper bounds and splitting control passed')



def verify_grid():
    import re
    from collections import Counter

    src = Path('FiveReverse.lean').read_text()

    def sparse(name):
        body = src.split('private def ' + name + ' ', 1)[1].split(':=', 1)[1].split('\n\n', 1)[0]
        result = Counter()
        for line in body.strip().splitlines():
            terms = line.replace(' ', '').split('*')
            coeff = int(terms[0])
            powers = dict()
            for term in terms[1:]:
                letter, _, exponent = term.partition('^')
                require(letter in ('x', 'y', 'g'), term)
                powers[letter] = int(exponent or '1')
            result[tuple(powers.get(letter, 0) for letter in 'xyg')] += coeff
        return result

    low = sparse('low')
    high = sparse('high')
    require(all(i+j <= 6 and k == 0 for i, j, k in low), 'low support')
    product = Counter()
    for (i, j, k), coeff in sparse('multiplier').items():
        require(k == 0, 'extra variable')
        for e, v in [(7, 1), (5, -42), (4, -44), (3, 465), (2, 900)]:
            product[i, j+e, 0] += coeff*v
            product[i+e, j, 0] -= 25*coeff*v
    product.subtract(low)
    for (i, j, k), coeff in high.items():
        require(i+j == k+13, 'wrong high degree')
        product[i, j, 0] -= coeff
    require(not any(product.values()), 'reverse polynomial identity')
    print('Reverse identity passed coefficient by coefficient')

    win = Path('FiveStrip.lean').read_text()
    windows = re.findall(r'window hx hy hf ([0-9 ]+) \(by decide', win)
    last, cells = 1200, 0
    for row in windows:
        c, d, r, z, lo, hi, J, K = map(int, row.split())
        delta = c**7 - 5*d**7
        require(lo <= last < hi and c*r == 1+z*d and hi < K*d and delta > 0, row)
        require(delta*lo*hi + 70*d**7 <= J*d**6*lo, row)
        for j in range(J+1):
            for k in range(K):
                x = r*j % d + k*d
                y = (c*x-j)//d
                cells += 1
                if x >= 1200:
                    require(block(y-4)[0] != 5*block(x-4)[0], (x, y))
        last = hi
    require(last > 10**30, 'strip coverage')
    print(f'{len(windows)} windows, {cells} cells, coverage through {last}')


def verify_rows(file, left, right):
    from collections import Counter
    src = Path(file).read_text()

    def terms(name, variables):
        body = src.split('def ' + name + ' ', 1)[1].split(':=', 1)[1].split('\n\n', 1)[0]
        for line in body.strip().splitlines():
            c, *factors = line.replace(' ', '').split('*')
            powers = Counter()
            for factor in factors:
                var, _, e = factor.partition('^')
                require(var in variables, factor)
                powers[var] += int(e or '1')
            yield tuple(powers[v] for v in variables), int(c)

    # Work in Z[u,t,y]/(y^2-t-4), with u=X-2 and t=Y^2-4.
    a = [-left]
    for shift in range(-1, 6):
        a = [shift*b+c for b, c in zip(a+[0], [0]+a)]
    diff = Counter()
    for r in (0, 1):
        for (i, j), c in terms('k'+str(r), 'xt'):
            for e, b in enumerate(a):
                diff[i+e, j, r] += c*b
            for e, b in enumerate([0, -15*right, -2*right, right]):
                if r:
                    diff[i, j+e, 0] += 4*c*b
                    diff[i, j+e+1, 0] += c*b
                else:
                    diff[i, j+e, 1] += c*b
        for (i, j), c in terms('l'+str(r), 'xt'):
            require(i+2*j+r <= 6, 'row degree')
            diff[i, j, r] -= c
        for (i, j, k), c in terms('h'+str(r), 'uvg'):
            require(i+j == k+13, 'row contact')
            diff[i, j, r] -= c
    require(not any(diff.values()), 'row identity')
    print(file, 'identity passed')


def probe():
    q, p = 18419912968496053762303845494, 29173819351277855503491551771
    delta = 25*q**7-p**7
    require(math.gcd(q, p) == 1 and 0 < delta and 25*q**7 < (p+1)**7, 'probe root')
    require(delta <= 42*(25*q**5-p**5) < 4*delta <= 1100*q**5, 'probe scale')
    require(math.isqrt(2*q+4)**2 != 2*q+4, 'probe square')
    print('Failed square reconstruction passed')


def lift_controls():
    for a, b in [(20,44), (20,248), (21,19), (21,73), (22,94), (22,198)]:
        for k in [0, 1, 2, 8, 32, 100]:
            t = 5**k
            n, m = 300000*t+a, 390300*t+b
            p, l, d = block(n)
            for j in range(k):
                step = 900*5**j
                modulus = 625*5**j
                choices = [i for i in range(5)
                           if (block(m+i*step)[0]-5*p) % modulus == 0]
                require(len(choices) == 1, (n, m, j, choices))
                m += choices[0]*step
            q, r, e = block(m)
            require(m >= n+7 and m % 300 == b and e == 5*d, (n, m))
            require((q-5*p) % (125*t) == 0 and (l-r) % t == 0 and l != r, (n, m))
            require(13*(n+4) <= 10*(m+4) and 3*(m+4) <= 4*(n+4), (n, m))
            # Independent CRT choice of dilation, avoiding a huge fifth-power tower.
            for other in (1, 12, 7*11*13, 2**30*3**20*101):
                scale = 12*other*pow(12*other, -1, 125*t)
                x, y = scale*(n+4), scale*(m+4)
                _, first, left = block(x-4)
                _, second, right = block(y-4)
                require((left, right) == (36, 180), (left, right))
                require((first-second) % (other*t) == 0 and first != second, (k, other))
                require((x-4) % 25 == a and (y-4) % 25 == b % 25, (x, y))
    for n in range(1, 3601):
        vals = [i//math.gcd(i,3600) for i in range(n+1,n+8)]
        require(all(math.gcd(x,y) == 1 for i,x in enumerate(vals) for y in vals[:i]), n)
    require(math.gcd(16//4,20//4) == 1, 'boundary control')
    require(math.gcd(8//2,12//2) != 1, 'insufficient stripping')
    print('144 modulus controls, unique digit and row coprimality checks passed')


if __name__ == '__main__':
    check_coefficients()
    check_blocks()
    verify_split()
    verify_grid()
    verify_rows('FiveRowPoly.lean', 5, 1)
    verify_rows('FiveMirrorPoly.lean', 1, 5)
    probe()
    lift_controls()
