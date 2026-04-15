# Erdős 261 Computational Research Engine

A lightweight Python toolkit for searching and verifying representations of the form

$$\frac{n}{2^n} = \sum_{i=1}^{k} \frac{a_i}{2^{a_i}}$$

where $a_1 < a_2 < \cdots < a_k$ are distinct positive integers.

## Background

[Erdős Problem #261](https://www.erdosproblems.com/261) asks three questions:

- **(A)** Are there infinitely many $n$ with such a representation? **Solved YES** — the Borwein–Loring family $n = 2^M - M - 1$ works for all $M \geq 3$.
- **(B)** Does every $n \ge 2$ have such a representation with at least two terms? **Open** — verified computationally up to $n = 10^4$ in the literature.
- **(C)** Does some rational $x$ admit $2^{\aleph_0}$ representations as $\sum a_k / 2^{a_k}$? **Open**.

This engine targets Question B computationally and provides tools for exploring the problem's structure. The code can also verify exact identities outside the strict $t\ge 2$ problem statement, so research notes should state explicitly when they are speaking about the Erdős question itself versus more general exact representations.

## Requirements

Python 3.10+ (stdlib only — no external dependencies). All arithmetic uses `fractions.Fraction` for exact results.

## Quick start

Run all commands from the `computation/` directory:

```bash
cd computation/
```

### Verify the Borwein–Loring infinite family

```bash
python -m erdos261 borwein-loring 3 12
```

Checks the identity $n/2^n = \sum_{j=1}^{M-1} (n+j)/2^{n+j}$ for $M = 3, \ldots, 12$.

### Greedy survey for $n = 1 \ldots N$

```bash
python -m erdos261 survey 500 -o results.json
```

Runs the greedy algorithm on each $n$ and writes a JSON summary. For the actual Erdős question, interpret the evidence starting at $n \ge 2$, since the problem requires at least two terms. Add `-v` for per-$n$ output.

### Exhaustive search for all representations of a given $n$

```bash
python -m erdos261 search 7 --max-k 10
```

Finds all representations with at most 10 terms. Uses the bounds of Tengely–Ulas–Zygadło (2020) to prune the search space.

### Verify a specific representation

```bash
python -m erdos261 verify 4 5 6
```

Checks whether $4/2^4 = 5/2^5 + 6/2^6$ (it does).

## Module API

```python
from erdos261.engine import (
    target,               # n/2^n as Fraction
    term,                 # a/2^a as Fraction
    verify_representation,  # exact check
    greedy,               # greedy algorithm
    borwein_loring_family,  # the solved infinite family
    search_all_representations,  # exhaustive backtracking
    survey,               # batch greedy run
)
```

## Known solutions for small $k$

The exhaustive enumeration for $k \leq 8$ is due to Tengely–Ulas–Zygadło (Theorem 2.5, 2020). This engine can independently reproduce those results:

```bash
# Reproduce the k=2 through k=8 enumeration for the known n values
python -m erdos261 search 4 --max-k 8
python -m erdos261 search 1 --max-k 8
python -m erdos261 search 11 --max-k 8
```

## Design choices

- **Exact arithmetic**: All computations use `fractions.Fraction`. No floating point is used anywhere in the search or verification logic.
- **No external dependencies**: The entire toolkit runs on the Python standard library.
- **Structural pruning**: The exhaustive search applies the upper bounds from Tengely–Ulas–Zygadło (2020): $n \leq 2^{k+1} - k - 2$ for fixed $k$, and $a_k \leq 2n + 2k \log_2 k$.
- **Research-oriented**: Output is JSON for downstream analysis. The code is intentionally simple and auditable.

## References

1. P. B. Borwein and T. A. Loring, *Some Questions of Erdős and Graham on Numbers of the Form $\sum g_n / 2^{g_n}$*, Mathematics of Computation **54** (1990), 377–394.
2. Sz. Tengely, M. Ulas, J. Zygadło, *On a Diophantine Equation of Erdős and Graham*, Journal of Number Theory **217** (2020), 445–459. [arXiv:2008.01501](https://arxiv.org/abs/2008.01501).
3. [Erdős Problems #261](https://www.erdosproblems.com/261).
