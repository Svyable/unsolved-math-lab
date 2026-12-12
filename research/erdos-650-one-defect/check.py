from itertools import combinations_with_replacement
from random import Random
from fractions import Fraction

def need(b, msg):
    if not b:
        raise RuntimeError(msg)

def multiples(d, x, k, N):
    return [b for b in range(x.numerator // x.denominator + 1, int(x + k*N) + 1)
            if x < b < x+k*N and b % d == 0]

def match(lists):
    owner = {}
    def aug(d, seen):
        for b in lists[d]:
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or aug(owner[b], seen):
                owner[b] = d
                return True
        return False
    return all(aug(d, set()) for d in lists)

cases = 0
for k in range(3, 5):
    for g in combinations_with_replacement(range(1, k*k+k), k):
        total = sum(g)
        if total >= k*k+k-1:
            continue
        s = total+1
        need(not (g[0]*g[1] >= s-1 and g[-2]*g[-1] >= s),
             ('profile', k, g, s))
        cases += 1
rng = Random(650)
for _ in range(300):
    k = rng.randrange(3, 11)
    N = rng.randrange(1, 60)
    x = Fraction(rng.randrange(2, 6*N), 2)
    lists = {d: multiples(d, x, k, N) for d in range(1, N+1)}
    good = [d for d, L in lists.items() if len(L) == k]
    bad = [d for d, L in lists.items() if len(L) != k]
    rng.shuffle(good)
    chosen = good[:k*k+k-2] + rng.sample(bad, min(1, len(bad)))
    need(match({d: lists[d] for d in chosen}), ('matching', k, N, x, chosen))
    cases += 1
need([max(b for b in multiples(d, Fraction(1), 3, 6) if b <= cut)
      for cut in (7, 13, 19) for d in (2, 3)] == [6,6,12,12,18,18],
     'naive nonadjacent pair falsifier')
need(multiples(6, Fraction(6), 3, 6) == [12,18], 'open endpoint')
print('PASS', cases, 'profile and interval checks; not a general proof')
