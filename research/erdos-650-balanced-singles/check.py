"""Independent integer replay of the balanced single-middle counterexample.

This does not assert a thirteen-stride Hall failure.  Its conclusion is the
opposite methodological point: ten fully closed single-middle rows can occur
in an actual divisibility window with four neighbors in each third.
"""
from fractions import Fraction
from math import gcd, lcm

N = 258
START = 213791802952164976868
PERIOD = 886444980314005156275
LEFT = [157, 169, 177, 189]
MIDDLE = [382, 386, 388, 392]
RIGHT = [587, 595, 607, 615]
STRIDES = [199, 203, 205, 209, 213, 215, 219, 223, 225, 229]
MATCHING = {225: 382, 229: 157, 213: 169, 219: 388, 223: 615,
            205: 587, 209: 386, 215: 392, 199: 189, 203: 595}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def neighbors(a, start=START):
    return [t for t in range(1, 3 * N) if (start + t) % a == 0]


def recover_start():
    """Generalized CRT reconstructed from the first actual hit of each row."""
    value, modulus = 0, 1
    for a in STRIDES:
        u = neighbors(a)[0]
        residue = -u % a
        common = gcd(modulus, a)
        require((residue - value) % common == 0, 'CRT compatibility')
        reduced = a // common
        multiplier = ((residue - value) // common
                      * pow(modulus // common, -1, reduced)) % reduced
        value += modulus * multiplier
        modulus *= reduced
        value %= modulus
    return value, modulus


def main():
    expected = LEFT + MIDDLE + RIGHT
    rows = [neighbors(a) for a in STRIDES]
    require(len(STRIDES) == len(set(STRIDES)) == 10, 'ten distinct strides')
    require(all(1 <= a <= N for a in STRIDES), 'stride bounds')
    require(sorted(set().union(*map(set, rows))) == expected, 'exact neighbor union')
    require(all(len(row) == 3 for row in rows), 'complete three-hit rows')
    require(all(sum(t in LEFT for t in row) == 1
                and sum(t in MIDDLE for t in row) == 1
                and sum(t in RIGHT for t in row) == 1 for row in rows),
            'one point in each third')
    require(all(v - u == z - v == a for a, (u, v, z) in zip(STRIDES, rows)),
            'actual progression steps')
    require(sum(2 * row[1] <= 3 * N for row in rows) == 5, 'five lower midpoints')
    require(sum(2 * row[1] > 3 * N for row in rows) == 5, 'five upper midpoints')
    require(recover_start() == (START, PERIOD), 'independent CRT reconstruction')
    require(lcm(*STRIDES) == PERIOD, 'exact repeat period')
    for shift in (0, 1, 2, 17):
        require([neighbors(a, START + shift * PERIOD) for a in STRIDES] == rows,
                'period translation')
    allowed = [a for a in range(1, N + 1) if set(neighbors(a)) <= set(expected)]
    require(allowed == STRIDES, 'no additional stride on the same twelve marks')
    require(set(MATCHING) == set(STRIDES) and len(set(MATCHING.values())) == 10,
            'positive full matching')
    require(all(t in neighbors(a) for a, t in MATCHING.items()), 'matching divisibility')
    require([neighbors(a, START + 1) for a in STRIDES] != rows,
            'endpoint perturbation must change the exact witness')
    # Every integer midpoint is strict, so these also transport to the open
    # windows starting at START-1/2; no accidental inclusion of either endpoint.
    x = Fraction(START * 2 - 1, 2)
    require(all(x < START + t < x + 3 * N for t in expected), 'real open-window control')
    require(neighbors(N, 0) == [N, 2 * N], 'excluded endpoint control')
    print('PASS: 10 actual strides; 12 neighbors; 4/4/4 thirds; 5/5 midpoint rows')
    print('PASS: CRT reconstruction, period translations, positive matching, perturbations')
    print('PASS: exhaustive 258-stride extension check; no additional eligible stride')


if __name__ == '__main__':
    main()
