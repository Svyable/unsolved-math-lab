"""
Core engine for Erdős Problem #261.

The central equation is:

    n / 2^n  =  sum_{i=1}^{k}  a_i / 2^{a_i}

where  a_1 < a_2 < ... < a_k  are distinct positive integers.

Equivalently, multiplying both sides by 2^{a_k}:

    n * 2^{a_k - n}  =  sum_{i=1}^{k}  a_i * 2^{a_k - a_i}

All computations use exact rational arithmetic (fractions.Fraction).
"""

from fractions import Fraction
from typing import Optional


def term(a: int) -> Fraction:
    """Compute a / 2^a as an exact Fraction."""
    return Fraction(a, 1 << a)


def target(n: int) -> Fraction:
    """Compute n / 2^n as an exact Fraction."""
    return Fraction(n, 1 << n)


def verify_representation(n: int, seq: list[int]) -> bool:
    """
    Check whether  n / 2^n == sum_{i} a_i / 2^{a_i}  exactly.

    Parameters
    ----------
    n : int
        The integer whose representation we check.
    seq : list[int]
        The list [a_1, ..., a_k] of distinct positive integers.

    Returns
    -------
    bool
        True if the identity holds exactly.
    """
    if len(seq) != len(set(seq)):
        return False
    if any(a < 1 for a in seq):
        return False
    lhs = target(n)
    rhs = sum(term(a) for a in seq)
    return lhs == rhs


def greedy(n: int, max_terms: int = 10000) -> Optional[list[int]]:
    """
    Greedy algorithm for finding a representation of n / 2^n.

    At each step, the algorithm picks the smallest index a >= current
    such that  a / 2^a <= remaining.

    This follows the approach of Borwein-Loring (1990) and the
    Mathematica implementation of Tengely-Ulas-Zygadło (2020).

    Parameters
    ----------
    n : int
        Positive integer to represent.
    max_terms : int
        Safety bound on number of terms (to prevent infinite loops for
        inputs where termination is unknown).

    Returns
    -------
    list[int] or None
        The representation [a_1, ..., a_k] if found within the term
        bound, else None.
    """
    remaining = target(n)
    if remaining <= 0:
        return None

    result = []
    # The first term must satisfy a_1 >= n+1 (Tengely-Ulas-Zygadło Thm 2.1).
    a = n + 1

    while remaining > 0 and len(result) < max_terms:
        t = term(a)
        if t <= remaining:
            result.append(a)
            remaining -= t
        a += 1

    if remaining == 0:
        return result
    return None


def borwein_loring_family(M: int) -> tuple[int, list[int]]:
    """
    Produce the Borwein-Loring family solution for parameter M >= 3.

    Returns (n, [a_1, ..., a_{M-1}]) where n = 2^M - M - 1 and
    a_i = n + i for i = 1, ..., M-1.

    These satisfy  n / 2^n = sum_{j=1}^{M-1} (n+j) / 2^{n+j}.
    """
    if M < 3:
        raise ValueError(f"M must be >= 3, got {M}")
    n = (1 << M) - M - 1
    seq = [n + j for j in range(1, M)]
    return n, seq


def search_all_representations(n: int, max_k: int = 12) -> list[list[int]]:
    """
    Exhaustive search for all k-term representations of n / 2^n
    with k <= max_k.

    Uses backtracking with the upper bound a_k <= 2n + 2k*log2(k)
    from Tengely-Ulas-Zygadło Theorem 2.8, and the constraint
    a_1 >= n+1 from Theorem 2.1.

    Parameters
    ----------
    n : int
        The integer to represent.
    max_k : int
        Maximum number of terms to search (default 12).

    Returns
    -------
    list[list[int]]
        All distinct representations found.
    """
    import math

    goal = target(n)
    solutions = []

    for k in range(2, max_k + 1):
        # Upper bound on a_k from Theorem 2.8 / Corollary 2.9
        upper = min(
            2 * n + int(2 * k * math.log2(max(k, 2))) + 1,
            (1 << (k + 2)) + int(2 * k * (math.log2(max(k, 2)) - 1)) - 4 + 1,
        )
        # Also n <= 2^{k+1} - k - 2  (Theorem 2.1)
        if n > (1 << (k + 1)) - k - 2:
            continue

        _backtrack(goal, k, n + 1, upper, [], Fraction(0), solutions)

    return solutions


def _backtrack(
    goal: Fraction,
    k: int,
    lo: int,
    hi: int,
    partial: list[int],
    partial_sum: Fraction,
    solutions: list[list[int]],
) -> None:
    """Recursive backtracking for k-term representations."""
    remaining_terms = k - len(partial)
    if remaining_terms == 0:
        if partial_sum == goal:
            solutions.append(list(partial))
        return

    deficit = goal - partial_sum
    if deficit <= 0:
        return

    for a in range(lo, hi + 1):
        t = term(a)
        if t > deficit:
            # All further a give even smaller terms; prune.
            break
        # Pruning: even adding the largest remaining terms can't reach goal.
        # Rough check: remaining terms, each at most a / 2^a (decreasing),
        # so the sum of the next (remaining_terms) terms starting at a
        # is at most remaining_terms * t. (Loose but fast.)
        if partial_sum + t * remaining_terms < goal:
            continue

        partial.append(a)
        _backtrack(goal, k, a + 1, hi, partial, partial_sum + t, solutions)
        partial.pop()


def survey(n_max: int, *, verbose: bool = False) -> dict[int, list[int]]:
    """
    Run the greedy algorithm for n = 1 .. n_max and collect results.

    Returns a dict  { n: representation }  for each n that has a
    greedy solution.  Values are lists [a_1, ..., a_k].
    """
    results = {}
    for n in range(1, n_max + 1):
        rep = greedy(n)
        if rep is not None:
            results[n] = rep
            if verbose:
                print(f"n={n:>5d}  k={len(rep):>3d}  a_k={rep[-1]:>8d}")
        elif verbose:
            print(f"n={n:>5d}  FAILED (greedy did not terminate in limit)")
    return results
