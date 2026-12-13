"""Independent exact replay of the same-gap modular obstruction.

Finite residues certify the polynomials used by Lean. Lean supplies the
all-input transfer from the actual block LCM. This is not a bounded LCM search.
"""
from fractions import Fraction
from math import lcm, prod


def require(test, message):
    if not test:
        raise RuntimeError(message)


def product(n):
    return prod(range(n + 1, n + 8))


def block(n):
    return lcm(*range(n + 1, n + 8))


def run():
    correction = [product(n) // block(n) for n in range(60)]
    ratios = sorted({Fraction(y, x) for x in correction for y in correction if x < y})
    pairs = [(r.denominator, r.numerator) for r in ratios]
    require(len(pairs) == 22, "actual correction spectrum changed")

    roots = {}
    for p in (17, 19, 23):
        for d in range(p):
            for i, (a, b) in enumerate(pairs):
                roots[p, d, i] = [
                    r for r in range(p)
                    if (a * product(r + d) - b * product(r)) % p == 0
                ]
    free = lambda p, d, i: not roots[p, d, i]
    require(all(
        (free(17, 8, i) and free(17, 9, i)) or
        (free(19, 7, i) and free(19, 12, i))
        for i in range(22)
    ), "two-prime kernel certificate changed")
    require([i for i in range(22) if not free(17, 8, i)] == [5, 6, 9, 15, 21],
            "five-ratio intermediate set changed")
    two_prime_gaps = [
        d for d in range(323)
        if all(free(17, d % 17, i) or free(19, d % 19, i) for i in range(22))
    ]
    require(two_prime_gaps == [26, 145, 178, 297], "two-prime gap classes changed")
    require(all(free(17, 8, i) or free(19, 8, i) or free(23, 8, i)
                for i in range(22)), "gap-eight certificate changed")
    require([i for i in range(22)
             if not free(17, 8, i) and not free(19, 8, i)] == [21],
            "third-prime necessity changed")
    require(pairs[21] == (1, 60) and not roots[23, 8, 21],
            "ratio sixty not excluded at the third prime")


    for r in range(60):
        for s in range(60):
            if correction[r] >= correction[s]:
                continue
            ratio = Fraction(correction[s], correction[r])
            a, b = ratio.denominator, ratio.numerator
            for modulus, prime in ((4, 2), (3, 3), (5, 5)):
                require(r % modulus != s % modulus or
                        (a % prime != 0 and b % prime != 0),
                        "actual correction carry-to-ratio bridge failed")
    for i, (a, b) in enumerate(pairs):
        if a % 2 and b % 2:
            require(free(17, 8, i) and free(17, 9, i), "odd-ratio cut changed")
        if (a % 3 and b % 3) or (a % 5 and b % 5):
            require(free(17, 7, i) and free(17, 10, i), "carry 3/5 cut changed")
    carry_cut = lambda d: (
        (d % 4 == 0 and d % 17 in (8, 9)) or
        ((d % 3 == 0 or d % 5 == 0) and d % 17 in (7, 10))
    )
    carry_classes = {d for d in range(1020) if d % 60 == 0 or carry_cut(d)}
    complete_one_prime = set()
    for d in range(1020):
        available = {Fraction(correction[(r + d) % 60], correction[r])
                     for r in range(60) if correction[r] < correction[(r + d) % 60]}
        if all(free(17, d % 17, ratios.index(ratio)) for ratio in available):
            complete_one_prime.add(d)
    require(carry_classes == complete_one_prime and len(carry_classes) == 99,
            "complete one-prime gap classification changed")
    require(carry_cut(8) and carry_cut(60), "modulo 68 specializations changed")

    n, d = 178621, 7
    require(Fraction(correction[(n + d) % 60], correction[n % 60]) == Fraction(15, 4),
            "disjoint modular-pass correction ratio changed")
    require(all((4 * product(n + d) - 15 * product(n)) % p == 0
                for p in (17, 19, 23)), "disjoint modular-pass control changed")
    require(block(n) != block(n + d), "modular necessity incorrectly treated as sufficiency")

    # An actual overlapping equality must survive all three modular tests.
    require(block(27) == block(28) and pairs[1] == (4, 5),
            "overlap positive control changed")
    require(all(27 % p in roots[p, 1, 1] for p in (17, 19, 23)),
            "same-gap test incorrectly excluded the overlapping equality")
    require(1 not in two_prime_gaps, "gap-one false exclusion")
    # Free choices of the two residues always have simultaneous zero products.
    require(all(product(p - 1) % p == 0 for p in (17, 19, 23)),
            "uncoupled-residue control changed")
    require(roots[19, 8, 21], "omitting prime 23 was not detected")
    require(block(0) == 420 and block(0) != block(8), "zero-start boundary")

    print("PASS: all 22 actual correction ratios; same-gap modular certificates "
          "at 17/19/23; four excluded gap classes modulo 323; "
          "carry cuts including gaps 8/60 modulo 68, gap eight modulo 7429; "
          "99 one-prime gap classes in independent replay; "
          "overlap, disjoint modular-pass, uncoupled-residue and omitted-prime controls")


if __name__ == "__main__":
    run()
