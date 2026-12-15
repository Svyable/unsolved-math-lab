#!/usr/bin/env python3
"""Independent exact-rational replay of the open 3N matching statement.

This uses augmenting paths on explicit divisibility edges. It does not reproduce
the three-block/cardinality proof in TenTransport.lean. Finite replay is evidence,
not a substitute for the universal Lean theorem. Checks remain active under -O.
"""
from itertools import combinations
import random

def require(ok, payload):
    if not ok:
        raise RuntimeError(payload)

def matching(strides, n, numerator, denominator=1, scale=3, closed=False):
    require(denominator > 0 and numerator >= denominator, "invalid start")
    upper = numerator + scale * n * denominator
    lo = (numerator + denominator - 1) // denominator if closed else numerator // denominator + 1
    hi = upper // denominator if closed else (upper - 1) // denominator
    edges = [tuple(range(((lo + a - 1) // a) * a, hi + 1, a)) for a in strides]
    owner = {}
    def augment(i, seen):
        for b in edges[i]:
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = i
                return True
        return False
    if not all(augment(i, set()) for i in range(len(strides))):
        return None
    witness = {strides[i]: b for b, i in owner.items()}
    require(len(witness) == len(strides), ("wrong witness size", strides, witness))
    require(len(set(witness.values())) == len(strides), "repeated witness")
    for a, b in witness.items():
        require(b % a == 0, ("nonmultiple", a, b))
        if closed:
            require(numerator <= denominator * b <= upper, "closed endpoint failure")
        else:
            require(numerator < denominator * b < upper, "strict endpoint failure")
    return witness

def main():
    exhaustive = 0
    for n in range(10, 15):
        for strides in combinations(range(1, n + 1), 10):
            for k in range(1, 3 * n + 1):
                for delta, den in ((0, 1), (1, 2), (1, 3), (2, 3)):
                    require(matching(strides, n, k * den + delta, den) is not None,
                            ("3N counterexample", strides, n, k, delta, den))
                    exhaustive += 1
    require(exhaustive == 223860, ("case count drift", exhaustive))

    # Shrinking the window to N creates a real negative case; closing its
    # endpoints incorrectly turns the same case positive.
    controls = 0
    for n in range(1, 21):
        require(matching((n,), n, n, scale=1) is None, ("open control", n))
        require(matching((n,), n, n, scale=1, closed=True) is not None,
                ("closed control", n))
        controls += 2

    # Starts far beyond floating-point exactness exercise exact endpoint logic.
    rng = random.Random(65010)
    for _ in range(100):
        n = rng.randrange(10, 501)
        strides = tuple(sorted(rng.sample(range(1, n + 1), 10)))
        den = rng.choice((1, 2, 3, 7))
        num = den * (10**30 + rng.randrange(1, 10000)) + rng.randrange(den)
        require(matching(strides, n, num, den) is not None,
                ("large-start counterexample", strides, n, num, den))
    print(f"PASS: {exhaustive} exhaustive ten-subset/rational-start cases, "
          f"{controls} open/closed controls, 100 large-start cases")

if __name__ == "__main__":
    main()
