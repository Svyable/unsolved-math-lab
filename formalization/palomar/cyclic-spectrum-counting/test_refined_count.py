"""Same-author finite controls for the CP-2 n-1 representation bound.

These tests enumerate generator assignments in S3, not abstract group elements.
The universal theorem is a separate proof draft and Lean development.
"""
from itertools import permutations, product

Q = tuple(permutations(range(3)))
ID = Q.index((0, 1, 2))
MUL = tuple(tuple(Q.index(tuple(a[b[i]] for i in range(3))) for b in Q) for a in Q)
INV = tuple(row.index(ID) for row in MUL)


def ordered_product(values: tuple[int, ...]) -> int:
    result = ID
    for a in values:
        result = MUL[result][a]
    return result


def evaluate(word: tuple[int, ...], window: tuple[int, ...]) -> int:
    return ordered_product(tuple(window[i-1] if i > 0 else INV[window[-i-1]] for i in word))


def satisfying(seq: tuple[int, ...], k: int, values: dict[tuple[int, ...], int]) -> bool:
    n = len(seq)
    w = [values[tuple(seq[(i+j) % n] for j in range(k))] for i in range(n)]
    return all(MUL[seq[i]][w[(i+1) % n]] == w[i] for i in range(n))


def test_refined_count_and_global_product() -> None:
    words = [(1, ()), (1, (-1,)), (1, (1, 1)),
             (2, (1, 2, -1, -2)), (2, (-1, 2)), (2, (1, 1, -2)),
             (3, (1, 2, -3, -1, 3, -2))]
    checked = 0
    for k, word in words:
        values = {a: evaluate(word, a) for a in product(range(len(Q)), repeat=k)}
        for n in range(2, 7):
            direct = {a for a in product(range(len(Q)), repeat=n) if satisfying(a, k, values)}
            closed = {a+(INV[ordered_product(a)],) for a in product(range(len(Q)), repeat=n-1)}
            reconstructed = {a for a in closed if satisfying(a, k, values)}
            assert direct == reconstructed
            assert all(ordered_product(a) == ID for a in direct)
            assert all(not any(len(set(a[i:i+k+1])) == 1 and a[i] != ID
                               for i in range(0, n-k-1, k+1)) for a in direct)
            q = len(Q)
            b, r = divmod(n-1, k+1)
            bound = (q**(k+1)-q+1)**b * q**r
            assert len(direct) <= bound <= q**(n-1)
            if k == 1 and word == (-1,):
                assert len(direct) == (3 if n % 2 == 0 else 1)
            checked += 1
    print(f"{checked} word/degree configurations; exact full and prefix enumeration agree")
