"""Cell 5: independent replay of PP-0008 collapse identities (723090fa) + new wedge/census computations.

Part 1: replay the exact script from research/collatz-one-halving-bridge-20261209.md §4.
"""
def T(n): return (3*n+1)//2 if n & 1 else n//2
def it(n, j):
    for _ in range(j): n = T(n)
    return n
def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

counts = [0]*8
for r in range(2, 65):
    for h in range(2, 129):
        mod = 2**(h+1)
        u0 = ((1 + 2**h) * pow(3**(r-1), -1, mod)) % mod
        for u in (u0, u0+mod, u0+3*mod):
            n = 2**r*u - 1; e = 3**r*u - 1
            assert v2(e) == 1 and v2(3**(r-1)*u - 1) == h
            k = (h-2)//2
            w = (3**(r-1)*u - 1)//2**h
            m = 3**(k+1)*w
            y = e//2
            assert it(n, r+1) == y
            for j in range(k):
                assert v2(y+1) == 1 and v2(3*((y+1)//2) - 1) == 1
                y = it(y, 2)
            assert y == 1 + 2**(h-1-2*k)*m
            counts[0] += 1
            if h % 2:
                assert y == 4*m+1 and it(y, 3) == T(m)
                counts[1] += 1
                if r <= 5:
                    assert m < n
                    counts[6] += 1
            else:
                assert y == 2*m+1 and v2(y+1) >= 2
                s = v2(y+1); g = v2(3**s*((y+1)//2**s) - 1)
                if g >= 2:
                    assert it(y, s+2) == it(m, s+1)
                    counts[2] += 1
                    if r == 4 and h >= 4:
                        assert m < n
                        counts[7] += 1
            if h >= 4*r+2:
                assert y < n
                counts[3] += 1
            if r == 2 and h != 2:
                assert y < n or (h % 2 and m < n)
                counts[4] += 1
            if r == 3 and h not in (2, 4):
                assert y < n or (h % 2 and m < n)
                counts[5] += 1
assert counts == [24003, 11907, 5973, 5490, 378, 375, 756, 98], counts
c = 0
for n in range(123, 2**20, 128):
    y = it(n, 3); z = it(y, 3)
    assert v2(n+1) == v2(y+1) == 2
    assert v2(9*((n+1)//4) - 1) == v2(9*((y+1)//4) - 1) == 1
    if z % 4 == 1:
        assert it(z, 2) < n
        c += 1
assert c == 4096, c
print("PART 1 REPLAY OK:", counts, c)
