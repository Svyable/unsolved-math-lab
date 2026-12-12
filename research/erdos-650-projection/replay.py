"""Rebuild exact endpoints; no assertions that disappear under python -O."""
from itertools import product
from math import factorial, gcd


def require(test, label):
    if not test:
        raise ValueError(label)


def audit(depth):
    seed = [(a, b) for a, b in product((0, 1, 3), repeat=2) if a != b]
    pairs = [(0, 0)]
    for _ in range(depth):
        pairs = [(7*a+u, 7*b+v) for a, b in pairs for u, v in seed]
    D = max(max(a,b) for a,b in pairs)
    H = factorial(2*D)
    h = H*D
    K, N, o = 12*h+1, 13*h+1, 6*h
    rows = [(K+H*(b-a), o+2*H*a) for a,b in pairs]
    require(len({d for d,_ in rows}) == 6**depth, "distinct strides")
    x, P = 0, 1
    for d, w in rows:
        require(0 < d <= N and gcd(d,P) == 1, "CRT legality")
        x += P*((-w-x)*pow(P,-1,d) % d)
        P *= d
    x += P
    marks = set()
    for d, w in rows:
        first = (x//d+1)*d
        last = ((x+3*N-1)//d)*d
        offsets = tuple(b-x for b in range(first,last+1,d))
        require(offsets == (w,w+d,w+2*d), "complete open-window hit list")
        marks.update(offsets)
    require(len(marks) == 3**(depth+1), "exact union size")
    if depth == 2:
        subset = rows[:28]
        require(len(set().union(*({w,w+d,w+2*d} for d,w in subset))) < 28,
                "28-stride Hall obstruction")
    print(f"depth {depth}: {len(rows)} strides, {len(marks)} distinct available multiples")


if __name__ == "__main__":
    for depth in (1,2,3):
        audit(depth)
