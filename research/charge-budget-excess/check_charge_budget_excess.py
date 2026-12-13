#!/usr/bin/env python3
"""Exact checker for ChargeBudgetExcess.lean (independent re-derivation).

Positive / falsifier / boundary controls, explicit raises so `python3 -O`
cannot strip them. Finite evidence only; never dressed as uniform.
"""
import random
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def ledgers(sys_, T):
    charge = sum(c for _, _, c in sys_)
    budget = sum(b for _, b, _ in sys_)
    excess = sum(max(c - T * b, 0) for _, b, c in sys_)
    slack = sum(max(T * b - c, 0) for _, b, c in sys_)
    capped = sum(min(c, T * b) for _, b, c in sys_)
    return charge, budget, excess, slack, capped


def main():
    rng = random.Random(20261212)
    trials = 0
    for _ in range(50000):
        n = rng.randrange(0, 9)
        sys_ = [(i, rng.randrange(0, 12), rng.randrange(0, 20)) for i in range(n)]
        T = rng.randrange(0, 5)
        charge, budget, excess, slack, capped = ledgers(sys_, T)
        # identity, spine, capped split (exact, Fraction-free integers)
        check(charge + slack == T * budget + excess, "identity")
        check(charge <= T * budget + excess, "spine")
        check(charge == capped + excess, "capped split")
        check(capped <= T * budget, "capped_le")
        # aggregation hides excess
        check(max(charge - T * budget, 0) <= excess, "aggregate")
        # antitone in price
        check(ledgers(sys_, T + 1)[2] <= excess, "antitone")
        # append split
        k = rng.randrange(0, n + 1)
        check(ledgers(sys_[:k], T)[2] + ledgers(sys_[k:], T)[2] == excess,
              "append")
        # excess has an address
        if n and excess > 2 * n:
            check(any(c - T * b > 2 for _, b, c in sys_), "address")
        # pointwise from aggregate
        for _, b, c in sys_:
            check(c <= T * b + excess, "pointwise")
        # relocation: larger charge on larger budget never worse
        if n >= 2:
            (l1, b1, c1), (l2, b2, c2) = sys_[0], sys_[1]
            if b1 <= b2 and c1 <= c2:
                check(max(c2 - T * b2, 0) + max(c1 - T * b1, 0)
                      <= max(c2 - T * b1, 0) + max(c1 - T * b2, 0),
                      "relocation")
        trials += 1

    # Rational-price shadow (#460 budgets 1/a): identity over Fractions.
    for _ in range(5000):
        owners = [(a, Fraction(1, a), Fraction(rng.randrange(0, 30), 7))
                  for a in range(1, rng.randrange(2, 15))]
        T = Fraction(rng.randrange(0, 40), 10)
        charge = sum(c for _, _, c in owners)
        budget = sum(b for _, b, _ in owners)
        excess = sum(max(c - T * b, Fraction(0)) for _, b, c in owners)
        slack = sum(max(T * b - c, Fraction(0)) for _, b, c in owners)
        check(charge + slack == T * budget + excess, "rational identity")

    # Controls: positive / falsifier / boundary (mirror Lean `controls`).
    check(ledgers([(0, 5, 5), (1, 3, 2)], 1)[2] == 0, "positive")
    check(ledgers([(29, 1, 2)], 1)[2] == 1, "falsifier excess")
    check(not (10 <= 1 * 3), "falsifier constant-1 transfer")
    check(ledgers([], 7)[2] == 0, "boundary empty")
    check(ledgers([(0, 0, 4)], 100)[2] == 4, "boundary zero budget")
    check(ledgers([(0, 9, 4)], 0)[2] == 4, "boundary zero price")
    check(ledgers([(0, 9, 0)], 3)[2] == 0, "boundary zero charge")
    # location sensitivity: same multisets, excess 9 vs 0; merged hides it
    a = [(0, 1, 10), (1, 10, 1)]
    b = [(0, 1, 1), (1, 10, 10)]
    check(ledgers(a, 1)[2] == 9 and ledgers(b, 1)[2] == 0, "location")
    check(ledgers([(0, 11, 11)], 1)[2] == 0, "merged hides")
    # strict paid edge: charge = R at budget R-1 is excess 1
    for R in range(1, 50):
        check(ledgers([(0, R - 1, R)], 1)[2] == 1, "equal rank unpaid")
        check(ledgers([(0, R - 1, R - 1)], 1)[2] == 0, "strict paid")

    print(f"PASS trials={trials} rational=5000 controls=ok")


if __name__ == "__main__":
    main()
