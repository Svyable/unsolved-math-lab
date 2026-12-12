"""Independent exact controls for the open-4N proof. No assertions are elided by -O."""
from fractions import Fraction
from itertools import combinations, product


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def maximum_matching(S, G):
    owner = {}
    adjacency = {a: [b for b in sorted(G) if b % a == 0] for a in S}

    def augment(a, seen):
        for b in adjacency[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = a
                return True
        return False

    return sum(augment(a, set()) for a in S)


def replay(N, k, S):
    S = tuple(S)
    G = {b for b in range(k + 1, k + 4*N)
         if any(b % a == 0 for a in S)}
    blocks = [{b for b in G if k + i*N < b <= k + (i+1)*N}
              for i in range(4)]
    require(set.union(*blocks) == G, ("partition", N, k, S))
    require(sum(map(len, blocks)) == len(G), ("disjoint", N, k, S))
    left = {(k+N-(k+N) % a, k+N-(k+N) % a+a) for a in S}
    right = {(k+3*N-(k+3*N) % a, k+3*N-(k+3*N) % a+a)
             for a in S if a < N}
    require(len(left) == len(S), ("left injective", N, k, S))
    require(len(right) == len([a for a in S if a < N]), ("right injective", N, k, S))
    require(all(u in blocks[0] and v in blocks[1] for u, v in left),
            ("left map", N, k, S))
    require(all(u in blocks[2] and v in blocks[3] for u, v in right),
            ("right map", N, k, S))
    a, b, c, d = map(len, blocks)
    require(len(S) <= a*b and len(S) <= c*d+1, ("capacities", N, k, S))
    if len(S) <= 18:
        require(len(S) <= len(G), ("Hall", N, k, S))
        require(maximum_matching(S, G) == len(S), ("matching", N, k, S))
    return blocks


replay(0, 1, [])

square_profiles = 0
for a, b, c, d in product(range(25), repeat=4):
    s = min(a*b, c*d+1)
    require(16*s <= (a+b+c+d)**2+12, ("uniform square", s, a, b, c, d))
    square_profiles += 1

profiles = 0
for a, b, c, d in product(range(19), repeat=4):
    s = min(18, a*b, c*d+1)
    require(s <= a+b+c+d, ("four profile", s, a, b, c, d))
    profiles += 1

require(19 <= 4*5 and 19 <= 5*4 and 18 <= 4*5 and 4+5+4+5 < 19,
        "nineteen occupancy wall")
require([b for b in range(6, 25) if b % 5 == 0] == [10, 15, 20],
        "strict upper endpoint")
require(tuple(map(len, replay(5, 5, [5]))) == (1, 1, 1, 0),
        "final cut really loses stride N")
require(tuple(map(len, replay(5, 6, [5]))) == (1, 1, 1, 1),
        "stride N without endpoint loss")

intervals = 0
for N in range(1, 9):
    for k in range(1, 21):
        for size in range(N+1):
            for S in combinations(range(1, N+1), size):
                replay(N, k, S)
                intervals += 1
for N in range(9, 19):
    for k in range(1, 80):
        replay(N, k, range(1, N+1))
        intervals += 1
real_windows = 0
for N in range(1, 19):
    for k in range(1, 20):
        for fraction in (Fraction(0), Fraction(1, 2), Fraction(999, 1000)):
            x = k + fraction
            require(all(x < b < x+4*N for b in range(k+1, k+4*N)),
                    ("floor inclusion", N, k, fraction))
            real_windows += 1
print(f"PASS {square_profiles} unrestricted-size square controls; {profiles} occupancy profiles; {intervals} interval/matching controls; "
      f"{real_windows} real-window inclusions; strict endpoint and nineteen-wall controls")
