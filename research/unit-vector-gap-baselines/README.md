# Unit-vector graph separation: exact deficit and a sharp baseline

**Status:** written mathematics; not a Lean formalization. This note audits a slide analysis supplied for review, which credits Joshua Duran's findings. It does not reproduce the slides or claim priority for the original deficit identity.

## Measure the ceiling before evaluating a method

Let $G=(V,E)$ be a simple graph, $N=|V|$, $M=\binom N2$, and $0<m=|E|<M$. Assign a real unit vector $v_i$ to each vertex, and let $\Delta$ be the mean inner product on edges minus the mean inner product on nonedges. The graph and the two averaging sets are fixed throughout.

Write $Q=\sum_{ij\in E}\|v_i-v_j\|^2$ for alignment loss and $B=\|\sum_i v_i\|^2$ for balance loss. Then

$$
\frac{N^2}{2(M-m)}-\Delta
=\frac{(M/m)Q+B}{2(M-m)}.
$$

Indeed, if $S_E$ is the edge inner-product sum and $S$ is the sum over all unordered pairs, then $S_E=m-Q/2$, $S=(B-N)/2$, and $\Delta=S_E/m-(S-S_E)/(M-m)$. Substitution gives the identity.

The ceiling is attained **if and only if** $Q=B=0$. In that case all vectors are equal within each connected component. If a component has $k>N/2$ vertices, its aligned resultant has length $k$, exceeding the total remaining length $N-k$. But this is an obstruction to zero balance **under zero alignment loss**, not an unconditional obstruction to zero balance.

**Negative control.** Give a triangle the vectors $e_1,-e_1,e_2$ and an isolated vertex the vector $-e_2$. The triangle contains three of the four vertices, yet $B=0$. The loss is $Q=8$; hence neither this example nor a zero balance measurement alone attains the ceiling.

## An exact benchmark: a clique with fewer isolated vertices

For $K_k\sqcup \ell K_1$ with $k>\ell\ge 1$, put $a=M/m$ and $s=\|\sum_{i\in K_k}v_i\|\in[0,k]$. Summing pairwise squared distances in the clique gives $Q=k^2-s^2$. The reverse triangle inequality gives $B\ge(s-\ell)_+^2$, where $x_+=\max(x,0)$. Thus

$$
aQ+B\ge a(k^2-s^2)+(s-\ell)_+^2\ge(k-\ell)^2.
$$

For $s\le\ell$, use $a\ge1$ and $k^2-\ell^2\ge(k-\ell)^2$. For $s\ge\ell$, subtract $(k-\ell)^2$ from the middle expression to obtain

$$
(k-s)\big[(a-1)(k+s)+2\ell\big]\ge0.
$$

Both inequalities are simultaneously attained: put each clique vector at $u$ and each isolate at $-u$ for any unit $u$. Consequently the exact maximum, not merely an upper bound, is

$$
\Delta_{\max}
=\frac{(k+\ell)^2-(k-\ell)^2}{2(M-m)}
=\frac{2k\ell}{M-m}.
$$

For $K_7\sqcup 5K_1$, $M=66$, $m=21$, and the optimum is $14/9$. The unconstrained ceiling is $8/5$; the unavoidable deficit is $2/45$.

## What to carry forward

- Report both losses and the fixed comparison sets, not only the headline gap.
- Compare against a witness attaining the true feasible optimum wherever one is known. A method matching the optimum is not evidence of advantage over the exact baseline.
- Use the triangle-plus-isolate example to catch any implementation or statement that confuses the ceiling's alignment condition with an unconditional claim about balance.

Independent finite controls used exact integer arithmetic: the identity on 1,062,784 combinations of nonempty, noncomplete graphs and embeddings into `{±e₁,±e₂}` on three through five labeled vertices, and the clique scalar inequality on 270,135 rational grid points for $2\le k\le30$, $1\le\ell<k$. These checks are controls; the displayed arguments prove the continuous claims.
