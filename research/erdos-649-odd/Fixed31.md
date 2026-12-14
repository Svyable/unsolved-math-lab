# Fixed (31,3) exclusion: classical completeness + exact computation

**Status: unconditional written/computational proof of a fixed pair using a known completeness theorem; the full proof is not yet formalized in Lean.** The exact global completeness bound is still an explicit premise of the Lean endpoint theorem. Neither an infinite family nor the reverse Tong conjecture is claimed.

## Completeness, not a heuristic scan

For a positive n with P(n),P(n+1)≤31, set x=2n+1 and write 4n(n+1)=D y² with D squarefree. Then x²−D y²=1, and both D and y are 31-smooth. D>1 and D lies among the 2047 nontrivial squarefree products of the eleven primes ≤31. The positive Pell solutions are the powers of the fundamental solution. Its y-coordinate divides every later y-coordinate, so a non-smooth fundamental y rejects the entire class.

The classical Lehmer completeness bound, in the squarefree-D form explicitly given in F. Najman's *On the largest prime factor of n(n+1)...* algorithm exposition (https://web.math.pmf.unizg.hr/~fnajman/cs.pdf, §2), is k≤max{(p_t+1)/2,12} for smooth y. Here k≤16, so only the first sixteen Pell powers are needed. See also D. H. Lehmer, *On a problem of Störmer*, Illinois J. Math. 8 (1964), 57–79, DOI https://doi.org/10.1215/ijm/1256067456. The algorithm uses ordinary exact continued fractions to obtain the fundamental solution, then exact integer recurrence and trial division by the eleven specified primes.

The independent Python program enumerated 482 distinct positive n with both n and n+1 31-smooth. The largest successor was 1611308700. For cross-checking, the program run with 41 as cutoff gives 869 pairs and largest successor 63927525376, and the counts for every prime cutoff through 41 agree with the published counts (OEIS A002071, https://oeis.org/A002071).

The 31-smooth bound gives a<31 and b<20 for any candidate n+1=2^a 3^b, b>0. There are exactly seven pairs with 31 dividing n and n+1≤1611308700. Each has a divisor r>1 not divisible by any integer from 2 through 31:

| a | b | n | r |
|---:|---:|---:|---:|
|1|6|1457|47|
|2|12|2125763|47|
|6|6|46655|43|
|7|12|68024447|2194337|
|11|6|1492991|2833|
|16|6|47775743|223|
|21|6|1528823807|1151|

Every such r has a prime divisor >31, contradicting P(n)=31. Thus there is no positive n with P(n)=31 and P(n+1)=3, using the classical completeness theorem and the exhaustive computation. The n=0 boundary is excluded by P(0)=0. Across the 41-smooth computation, the only excluded primes ≤41 for q=3 are 3 (trivial) and 31.

## Reproduction and Lean wall

    python3 research/erdos-649-odd/stormer_fixed.py --max-prime 31
    python3 -O research/erdos-649-odd/stormer_fixed.py --max-prime 41

Executed both modes independently in the current session. At 31: 2047 classes, 1573 rejected by fundamental y, 474 retained, 7584 Pell powers checked, 109140 continued-fraction steps. At 41: 8191 classes, 7310 rejected, 881 retained, 18501 powers checked, 1832120 continued-fraction steps.

Fixed31.lean targets the seven-row arithmetic certificate and actual bounded endpoint exclusion, using the exact primitive-ray module from PR #186. The missing formalization is specifically the completeness theorem plus exact verification of the Pell table:

    ∀ n : ℕ, n.maxPrimeFac ≤ 31 →
      (n + 1).maxPrimeFac ≤ 31 → n + 1 ≤ 1611308700

This is the premise of fixed31_of_complete_bound, not an added global assumption or a placeholder proof. The prior-art check establishes the classical method and count; no claim of historical novelty for the fixed pair. Do not submit as a complete machine proof of the reverse conjecture.
