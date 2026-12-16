# Erdős 156: a signed-triple moment obstruction

Date: 2026-12-12. AI-assisted derivation. This is a lower-constant variant for maximal strong Sidon sets. The original upper-existence problem is a separate target. Priority and best-known-constant status have not been established.

## Exact finite target

Let $N$ be a natural number with $N\ge100$, and let $A\subseteq\{1,\ldots,N\}\subset\mathbb Z$ be inclusion-maximal strong Sidon: all unordered two-term sums, including repeated summands, are distinct. Write $m=|A|$. The main statement is

    2400 (N - 2 m²) < 1199 max(2N, m³).

Subtraction is in the rationals in Lean, with integer cardinalities cast explicitly. It is not truncated natural subtraction. The statement has no density, asymptotic, independence, moment or coverage hypothesis beyond the displayed concrete Sidon assumptions; these facts are proved for its actual finite distributions.

The main declaration is `Erdos156MomentDeficit.maximalStrongSidon_finite_gap` in `SidonGap.lean`. Exact-commit certification is determined by the dedicated GitHub Actions workflow and its axiom audit. A declaration's presence in source alone is not a certificate.

## Shape before vocabulary

Try to cover each position of the interval by a signed triple $b+c-a$. Except for a quadratic number of exceptional positions, maximality forces a representation with $b\ne c$. Swapping the two positive entries gives two ordered representations.

If almost all of the available triple mass paid for this coverage with no waste, the signed-triple law would be close to the uniform interval law. Their centered fourth moments prevent that. The proof exposes the obstruction through one polynomial, then converts the resulting probability gap back into a counting inequality.

The backwards chain is:

1. Finite cardinality gap from a strict deficit in probability overlap.
2. Overlap deficit from total variation greater than $1/1200$.
3. Separation from a quartic with nonnegative expectation under the triple law and negative expectation under the uniform grid.
4. The sign difference from independence, equal variances, and exact finite grid sums.
5. Concrete arithmetic representations supply the actual probability laws and their multiplicities.

## 1. Maximality supplies double coverage

A failed insertion of $x\notin A$ produces exactly one of the two obstruction shapes

    x+a=b+c, or 2x=b+c,    a,b,c in A.

Collisions between two sums of the form $x+a$ are trivial. Define the conservative exception set used by Lean:

    E = {2a-b : a,b in A} union {floor((a+b)/2) : a,b in A}.

Rounded midpoints deliberately overcount genuine integral midpoints. The first set already contains $A$, and $|E|\le2m^2$. Outside $E$, insertion obstruction gives $x=b+c-a$ with $b\ne c$. Hence at least two ordered triples represent each good point.

The controls are essential: $A=\{1,3\}\subset[1,3]$ leaves $x=2$ blocked only by a midpoint and gives zero triples; $A=\{1,2\}\subset[1,3]$ gives only one triple at $x=3$. Both are maximal strong Sidon sets. A positive control $A=\{1,2,4\}\subset[1,5]$, $x=5$, has two representations outside the exceptions.

## 2. A fourth-moment constraint

Choose $X_1,X_2,X_3$ independently and uniformly from $A/N$, and put $Y=X_1+X_2-X_3$. If the source variance and fourth central moment are $v,k$, then

    Var(Y)=3v,
    E[(Y-EY)^4]=3k+18v²,
    k >= v².

Consequently $3E[(Y-EY)^4]\ge7\operatorname{Var}(Y)^2$.

The moment module proves a wider bridge. For three independent centered inputs with variances $v_i$ and fourth moments $k_i$,

    E[S⁴] = k₁+k₂+k₃+6(v₁v₂+v₁v₃+v₂v₃)
          >= 3(v₁+v₂+v₃)² - 2(v₁²+v₂²+v₃²).

Thus equal variance suffices even when the laws differ and are skewed. No division by variance is used, so degenerate inputs remain covered.

## 3. One quartic separates the laws

Set

    P(z)=z⁴-(7/18)z²+7/432.

Writing $V=\operatorname{Var}(Y)$, the moment constraint gives

    E[P(Y-EY)] >= (7/3)(V-1/12)² >= 0.

For the uniform grid $U_N\in\{1/N,\ldots,1\}$, with $u=(N+1)/(2N)$, exact finite sums give

    E[(U_N-u)²]=(N²-1)/(12N²),
    E[(U_N-u)³]=0,
    E[(U_N-u)⁴]=(N²-1)(3N²-7)/(240N⁴),
    E[P(U_N-u)]=-1/270-1/(108N²)+7/(240N⁴) <= -1/270  (N>=2).

The module proves the four power-sum identities by induction before deriving these moments.

Suppose the total variation distance is at most $1/1200$, where total variation is **one half** the L1 distance. The common support lies in $[-1,2]$, so the means differ by at most $1/400$. For $N\ge100$, all centered support points lie in $[-377/250,377/250]$, on which $P$ has oscillation at most $13/3$.

With $d=EY-u$, symmetry of the reference grid gives

    E[P(U_N-EY)] <= -1/270+d²/9+d⁴
                 <= -1/270+1/(9·400²)+1/400⁴.

Bounded-function comparison under total variation gives an expectation error at most $13/3600$. The exact contradictory margin is

    1/270 - 1/(9·400²) - 1/400⁴ - 13/3600
      = 63519973/691200000000 > 0.

Therefore

    dTV(Law(Y),Law(U_N)) > 1/1200.

`signed_grid_tv_separation` applies this to actual finite source weights and the actual grid; the grid moments are discharged, not supplied by the caller.

## 4. Return to the interval

The signed atom at $x/N$ has mass exactly

    #{(b,c,a) in A³ : b+c-a=x}/m³.

Normalization $x\mapsto x/N$ is injective for positive $N$. Let $G=[1,N]\setminus E$, $g=|G|$, and $M=\max(2N,m^3)>0$. At every normalized good point, both laws have mass at least $2/M$: the triple law by double coverage and the grid law because $1/N\ge2/M$. Thus

    1-dTV = sum_x min(p_x,q_x) >= 2g/M.

The strict separation yields $2400g<1199M$. Since $N\le g+2m^2$, the claimed finite inequality follows.

This argument retains the actual fiber multiplicities. Replacing a multiset of triples by an unweighted image would invalidate the probability bridge.

## Written consequences: separate certification status

The finite theorem implies, in ordinary mathematics,

    liminf M(N)³/N >= 2400/1199 > 2,

where $M(N)$ is the minimum cardinality of a maximal strong Sidon subset of $[1,N]$. On any subsequence with $m^3/N$ bounded, $m^2/N\to0$; divide the finite inequality by $N$. A subsequence with ratio at most a fixed $t<2400/1199$ would give $2400\le1199\max(2,t)<2400$.

The limit statement is **not yet a Lean declaration**. A sharper written exception count gives

    1200(2N-3m²+m) < 1199 max(2N,m³).

That sharper finite statement and the general $B_h$ extension in `MOMENT-AUDIT.md` are also written results, not certified clones of the Lean theorem.

The earlier $1/2000$ separation and coefficient $4000/1999$ remain in `MomentCore.lean` as the original rational control; the quartic route is stronger.

## Lean modules and verification

| Module | Obligation |
|---|---|
| FiniteMoments | Finite expectation identities; independent unequal-variance lower bound; equal-variance and iid kurtosis |
| SidonCoverage | Exact insertion classification; explicit exceptions; nonempty maximal sets; two ordered representations; three kernel-reduced controls |
| FiniteTV | Half-L1 normalization; oscillation comparison; overlap identity and domination |
| MomentPolynomial | Quartic sign, range, shift and strict rational separation certificate |
| ProductLaw | Product weights, pushforward fibers, normalization, actual signed-law moments |
| UniformGrid | Inductive power sums, exact rational grid moments and boundary control |
| SidonProbability | Integer normalization, fiber identity, representation count divided by m³ |
| SidonGap | Actual-law separation and the finite maximal-Sidon inequality |

The project pins Lean `v4.36.0` and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with transitive dependencies recorded in `lake-manifest.json`.

The workflow checks out the exact pull-request head, builds with warnings as errors, prints transitive axioms for an explicit declaration list, and rejects proof escapes and axioms outside `propext`, `Classical.choice`, `Quot.sound`. Python controls run normally and under optimization, using explicit checks and exact rational arithmetic.

`check156.py` exhausts 696 maximal sets for $N\le13$, then checks 50 seeded maximal sets for $100\le N\le1000$. It verifies the stronger finite inequality and the conservative rounded-midpoint adapter. `check_bridges.py` checks a sharp quartic equality case, nonidentical equal-variance inputs, TV normalization, the rational margin, and essential-hypothesis falsifiers. Finite tests supplement the universal proof.

## Falsifiers and exact walls

- Independence removed: $X_1=X_2=X_3=U_N$ gives $Y=U_N$, so TV is zero.
- Equal variance removed: independent $U_N,0,0$ also gives the uniform reference exactly.
- Maximality removed: moment inequalities remain true, but interval coverage need not hold.
- Diagonal or midpoint exceptions omitted: the explicit three-point interval controls disprove double coverage.
- The local strong Sidon predicate must be connected explicitly to any upstream Formal Conjectures declaration before an upstream status claim.
- Asymptotic, sharper-exception and $B_h$ statements retain their written-only status until their own bridges compile.
- Duplicate search and best-known status are unresolved; no Palomar submission has been made.

## Prior art and provenance

- Existing exact elementary count: $N\le(m^3+m)/2$, https://erdosproblems.ai/wiki/research/erdos_156/foundations/lower_bound . The leading coefficient 2 is prior art.
- Howe, Huffman, Kohlmeyer and Kruer, *Small maximal integer Sidon sets by finite phase colorings*, https://hexagonmath.org/2611.00767v1 , Nov 21, 2026, CC BY 4.0. This addresses the separate upper-existence target and links its Lean verification.
- Formal Conjectures upper-bound record: https://github.com/google-deepmind/formal-conjectures/pull/9341 .
- Ruzsa, *A small maximal Sidon set*, Ramanujan Journal 2 (1998), 55–58, https://doi.org/10.1023/A:1009757824153 .
- Searches for maximal-Sidon leading lower constants, signed convolution and fourth-moment obstruction did not locate this exact statement. That is a bounded search, not priority certification.
- No source proof or source code was copied. Repository reuse rights are not inferred from the manuscript's license.
