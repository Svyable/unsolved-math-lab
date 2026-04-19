#!/usr/bin/env python3
"""
Block family analysis for Erdős Problem 260.
Analyzes sequences A = ∪_j [j^3, j^3 + floor(c * log j)]
"""
import math
from decimal import Decimal, getcontext

getcontext().prec = 50

def generate_block_sequence(c, max_j):
    """Generate the block union sequence for given c."""
    a = []
    for j in range(1, max_j + 1):
        N_j = j**3
        L_j = int(c * math.log(j))
        for m in range(L_j + 1):
            a.append(N_j + m)
    return sorted(set(a))

def analyze_sequence(a, max_n=1000):
    """Analyze properties of the sequence."""
    a = a[:max_n]
    n = len(a)

    # Count density check: a_n/n for various n
    density_checks = []
    for check_n in [10, 50, 100, 500, min(1000, n)]:
        if check_n <= n:
            density_checks.append((check_n, a[check_n-1] / check_n))

    # Gap analysis
    gaps = [a[i+1] - a[i] for i in range(min(n-1, 100))]
    avg_gap = sum(gaps) / len(gaps) if gaps else 0
    max_gap = max(gaps) if gaps else 0

    # Logarithmic gap criterion check (Proposition 3)
    log_criterion = []
    for i in range(min(n-1, 50)):
        g = a[i+1] - a[i]
        log_term = math.log2(a[i+1] + 1)
        ratio = g / log_term if log_term > 0 else 0
        log_criterion.append((a[i+1], g, log_term, ratio))

    return {
        'n': n,
        'a_max': a[-1] if a else 0,
        'density_checks': density_checks,
        'avg_gap': avg_gap,
        'max_gap': max_gap,
        'log_criterion': log_criterion
    }

def compute_tail_bound(a, N_idx):
    """
    Compute tail bound from Proposition 3.
    T_N ≤ q * 2^{1-g_N} * (a_{N+1}+1)
    """
    if N_idx >= len(a) - 1:
        return None
    g_N = a[N_idx + 1] - a[N_idx]
    a_next = a[N_idx + 1]
    bound = 2**(1 - g_N) * (a_next + 1)
    log2_a_next_plus_1 = math.log2(a_next + 1)

    return {
        'g_N': g_N,
        'a_next': a_next,
        'log2_a_next_plus_1': log2_a_next_plus_1,
        'bound': bound,
        'g_N_over_log': g_N / log2_a_next_plus_1 if log2_a_next_plus_1 > 0 else 0
    }

def check_c_values():
    """Check various c values."""
    print("=" * 80)
    print("BLOCK FAMILY ANALYSIS: A = ∪_j [j^3, j^3 + floor(c * log j)]")
    print("=" * 80)

    for c in [0.1, 0.5, 1.0, 2.0, 5.0, 10.0]:
        print(f"\n{'='*40}")
        print(f"c = {c}")
        print(f"{'='*40}")

        a = generate_block_sequence(c, 100)
        if len(a) < 10:
            print(f"Sequence too short: only {len(a)} elements")
            continue

        print(f"Sequence length: {len(a)}")
        print(f"First 20 terms: {a[:20]}")
        print(f"Last 10 terms: {a[-10:]}")

        # Show gaps in first few blocks
        print("\nSample gaps (a_{n+1} - a_n):")
        for i in range(min(20, len(a)-1)):
            g = a[i+1] - a[i]
            log_term = math.log2(a[i+1] + 1)
            print(f"  gap[{i}] = {g:4d}, log2(a+1) = {log_term:.2f}, ratio = {g/log_term:.3f}")

        # Check big gaps (between blocks)
        print("\nLarge gaps (between blocks):")
        prev_block_end = None
        for j in range(1, 20):
            N_j = j**3
            L_j = int(c * math.log(j))
            block_start = N_j
            block_end = N_j + L_j
            if prev_block_end is not None:
                gap = block_start - prev_block_end - 1
                log_term = math.log2(block_start + 1)
                print(f"  Between block {j-1} and {j}: gap = {gap:6d}, log2 = {log_term:.2f}, ratio = {gap/log_term:.3f}")
            prev_block_end = block_end

        # Check if criterion is satisfied
        print("\nChecking Proposition 3 criterion (gap/log2(a+1) > 1):")
        criterion_holds_count = 0
        for i in range(len(a) - 1):
            g = a[i+1] - a[i]
            log_term = math.log2(a[i+1] + 1)
            if g > log_term:
                criterion_holds_count += 1

        print(f"  Criterion met {criterion_holds_count} times out of {len(a)-1} gaps")
        print(f"  Percentage: {100*criterion_holds_count/len(a):.1f}%")

def compute_sum_precise(c, num_terms=None):
    """Compute the sum S = sum a_n / 2^{a_n} with high precision."""
    a = generate_block_sequence(c, 200)
    if num_terms:
        a = a[:num_terms]

    # Use Decimal for higher precision
    S = Decimal(0)
    for a_n in a:
        S += Decimal(a_n) / (Decimal(2) ** Decimal(a_n))

    return S, len(a)

def find_rational_test():
    """
    Test whether the sum might be rational for any c.
    This is not conclusive but can give hints.
    """
    print("\n" + "=" * 80)
    print("SEARCHING FOR RATIONAL COUNTEREXAMPLES")
    print("=" * 80)

    for c in [0.1, 0.5, 1.0, 2.0, 5.0]:
        print(f"\nTesting c = {c}...")
        a = generate_block_sequence(c, 50)

        if len(a) < 10:
            continue

        # Compute partial sums with increasing precision
        for precision in [30, 60, 120]:
            getcontext().prec = precision
            S, n = compute_sum_precise(c)

            # Check if denominator might be reasonably small
            # by converting to a fraction with large denominator
            from fractions import Fraction
            # Try to approximate as rational
            # This is a heuristic
            pass

        print(f"  c = {c}: {len(a)} terms, partial sum computed")

if __name__ == "__main__":
    check_c_values()
    find_rational_test()