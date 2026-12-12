"""Exact finite integration controls; Lean proves the unbounded theorem."""
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def neighborhood(divisors, N, x, scale=3):
    return {b for b in range(int(x), int(x + scale*N) + 2)
            if x < b < x + scale*N and any(b % a == 0 for a in divisors)}


def matching(divisors, N, x):
    graph = {a: sorted(neighborhood([a], N, x)) for a in divisors}
    owner = {}
    def augment(a, seen):
        for b in graph[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = a
                return True
        return False
    require(all(augment(a, set()) for a in divisors), 'matching failed')
    require(len(owner) == len(divisors), 'matching cardinality')
    require(len(set(owner.values())) == len(divisors), 'divisor injection')
    require(all(x < b < x + 3*N and b % a == 0 for b, a in owner.items()),
            'actual open-window divisibility')
    return owner


hall_cases = 0
for N in range(1, 11):
    for k in range(3*N + 1):
        for mask in range(1 << N):
            S = [a for a in range(1, N+1) if mask & (1 << (a-1))]
            G = neighborhood(S, N, k)
            L = {b for b in G if b <= k+N}
            M = {b for b in G if k+N < b <= k+2*N}
            R = {b for b in G if k+2*N < b}
            first = [(k+N-(k+N) % a, k+N-(k+N) % a+a) for a in S]
            second = [(k+2*N-(k+2*N) % a, k+2*N-(k+2*N) % a+a)
                      for a in S if a < N]
            require(len(set(first)) == len(S), 'first-cut injection')
            require(all(u in L and v in M for u, v in first), 'first-cut carrier')
            require(len(set(second)) == len(second), 'second-cut injection')
            require(all(u in M and v in R for u, v in second), 'strict right edge')
            require(len(S) <= len(L)*len(M), 'left product bound')
            require(len(S) <= len(M)*len(R)+1, 'right product bound')
            require(len(S) <= len(G), 'Hall inequality')
            hall_cases += 1

real_cases = 0
for N in (0, 1, 2, 5, 9, 10, 11, 12, 20, 100):
    sets = [list(range(1, min(N, 10)+1)), list(range(max(1, N-9), N+1))]
    for S in sets:
        for k in (1, N+1, 3*N+1):
            for delta in (Fraction(0), Fraction(1, 3), Fraction(2, 3)):
                x = k + delta
                require(neighborhood(S, N, k) <= neighborhood(S, N, x),
                        'floor-window transport')
                matching(S, N, x)
                real_cases += 1

# A lost right endpoint cannot be included by a nonstrict replacement.
require((2-2 % 1, 2-2 % 1+1) == (2, 3), 'endpoint pair')
require(3 not in neighborhood([1], 1, 0), 'open endpoint is absent')
require(3 in neighborhood([1], 1, Fraction(1, 2)), 'perturbed endpoint')
# The finite core's countermodel has doubles but lacks the third multiple.
G = {10, 11, 12, 13, 15, 19, 27, 43, 44}
require(all(2*t-11 in G for t in (12, 13, 15, 19)), 'double closure control')
require(11+3*(12-11) not in G, 'intermediate closure falsifier')

# Independent exact CRT control: replacing 3N by 2N is false, even at m=10.
N, x = 113, 53241485121
t = x + 97
A6 = [99, 101, 105, 107, 111, 113]
A10 = [1, 2, 3, 4] + A6
require(t % (101*107*113) == 0 and (t+2) % 128205 == 0, 'CRT pin')
require(neighborhood(A6, N, x, 2) == {t, t+2, t+101, t+107, t+113},
        'five neighbors for six strides at 2N')
require(x % 99 == 0, 'left endpoint sensitivity')
require(neighborhood(A6, N, x-Fraction(1, 3), 2) ==
        {x, t, t+2, t+101, t+107, t+113}, 'offset perturbation boundary')
matching(A10, N, x)
require(hall_cases == 57348, 'control count changed')
require(real_cases == 180, 'real control count changed')
print(f'PASS: {hall_cases} exact Hall/cut cases; {real_cases} real-window matchings; '
      'open-endpoint, perturbation, missing-multiple and 2N CRT falsifiers')
