"""Independent exact graph checks for arbitrary phase classes.

The tests enumerate membership directly; they do not use last-hit arithmetic,
the middle cut inequalities, or the opposite-corner proof.
"""
from fractions import Fraction
from itertools import product
from random import Random


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def matching(N, k, strides, phases):
    neighbors = {
        a: [b for b in range(k + 1, k + 3 * N) if (b + phases[a]) % a == 0]
        for a in strides
    }
    owner = {}

    def augment(a, seen):
        for b in neighbors[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = a
                return True
        return False

    require(all(augment(a, set()) for a in strides), "matching failure")
    answer = {a: b for b, a in owner.items()}
    require(len(answer) == len(strides), "stride enumeration")
    require(len(set(answer.values())) == len(strides), "distinct marks")
    for a, b in answer.items():
        require(k < b < k + 3 * N, "strict integer endpoints")
        require((b + phases[a]) % a == 0, "prescribed phase")
    return answer


def main():
    exhaustive = 0
    # Each modulus is absent or has one of all of its possible phases.
    for N in range(1, 7):
        axes = [[None] + list(range(a)) for a in range(1, N + 1)]
        starts = sorted({0, 1, N - 1, N, 2 * N, 17})
        for assignment in product(*axes):
            phases = {a: r for a, r in enumerate(assignment, 1) if r is not None}
            for k in starts:
                matching(N, k, tuple(phases), phases)
                exhaustive += 1
    rng = Random(650)
    randomized = 0
    for N in (12, 37, 97):
        for _ in range(256):
            strides = tuple(sorted(rng.sample(range(1, N + 1), 12)))
            phases = {a: rng.randrange(10**9) for a in strides}
            k = rng.randrange(1, 10**6)
            answer = matching(N, k, strides, phases)
            for fraction in (Fraction(0), Fraction(1, 3), Fraction(999, 1000)):
                x = k + fraction
                require(all(x < b < x + 3 * N for b in answer.values()), "real floor transport")
            randomized += 1

    # Incompatible phases cannot be obtained by one common translation.
    require(not any(q % 2 == 0 and (q + 1) % 4 == 0 for q in range(4)), "CRT null")
    matching(4, 1, (2, 4), {2: 0, 4: 1})
    # Lift phases by arbitrary multiples of their moduli without changing hits.
    base = matching(10, 10, (2, 4, 10), {2: 0, 4: 1, 10: 1})
    lifted = matching(10, 10, (2, 4, 10), {2: 2*10**9, 4: 4*10**9+1, 10: 10*10**9+1})
    require(base == lifted, "large phase invariant")
    require([b for b in range(11, 40) if b % 10 == 0] == [20, 30], "aligned open endpoint")
    require([b for b in range(11, 40) if (b + 1000001) % 10 == 0] == [19, 29, 39], "shifted endpoint")
    # Distinct strides are indispensable: three copies of modulus 10 with
    # phase zero would have only two eligible marks in (10,40).
    duplicate_neighbors = {b for b in range(11, 40) if b % 10 == 0}
    require(len(duplicate_neighbors) < 3, "duplicate-stride falsifier")
    print("PASS", exhaustive, "exhaustive phase/subfamily/start checks;",
          randomized, "twelve-stride assignments; boundary and incompatible-phase controls")


if __name__ == "__main__":
    main()
