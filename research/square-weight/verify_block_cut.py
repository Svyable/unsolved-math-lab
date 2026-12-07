"""Author-side free-word checks for the block-cut note (not an embedding verifier)."""
from itertools import product


def mul(*words):
    out = []
    for w in words:
        for i in w:
            if out and out[-1] == -i:
                out.pop()
            else:
                out.append(i)
    return tuple(out)


def inv(w):
    return tuple(-i for i in reversed(w))


def psi(w):
    return tuple(-i for i in w)


def delta(w):
    return mul(inv(w), psi(w))


def words(letters, length):
    return {mul(w) for n in range(length+1) for w in product(letters, repeat=n)}


def square(w):
    return mul(w,w)


def main():
    us = words((1,-1,2,-2),3)
    vs = words((3,-3,4,-4),3)
    checks = 0
    for u in us:
        for v in vs:
            d = delta(u)
            e = mul(psi(v),inv(v))
            assert mul(v,delta(mul(u,v)),inv(v)) == mul(d,e)
            assert mul(v,square(delta(mul(u,v))),inv(v)) == square(mul(d,e))
            checks += 1
    # Boundary arithmetic: a minimal counterexample cannot have a one-crossing
    # cut unless both local counts equal the local factor count minus one.
    cuts = 0
    for n in range(2,31):
        for na in range(1,n):
            nb = n-na
            for c in (0,1):
                for a in range(n-c):
                    for b in range(n-c-a):
                        if a+c >= na and b+c >= nb:
                            assert c == 1 and a == na-1 and b == nb-1
                        cuts += 1
    # Check explicit degenerate extension: d=delta(ab) is involutory
    # in the old quotient, so delta(d)=d^-2 and the new factor is killed.
    d = delta((1,2))
    assert delta(d) == inv(square(d))
    c=(3,)
    assert mul(c,delta(mul(d,c)),inv(c)) == mul(inv(square(d)),inv(square(c)))
    print(f'PASS: {checks} block cocycle pairs; {cuts} cut-count tuples; degenerate extension identity')


if __name__ == '__main__':
    main()
