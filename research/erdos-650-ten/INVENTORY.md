# Global inventory bound for the open 3N variant

## Exact scope and status

This extension concerns the exact `Erdos650Three.Good` and `f3` definitions in
Target.lean. For every natural N, every A contained in {1,...,N}, and every real
x >= 1, the selected multiples lie in the open interval (x,x+3N). No integral
start, closed endpoint, bounded N, or cardinality cap is substituted.

The baseline ten-point files are unchanged from
`cd4bcde1a5a0b15225df7ba08328137208201289`, which passed the full dedicated
[exact-head run 48980523870](https://github.com/Svyable/unsolved-math-lab/actions/runs/48980523870).
The new Inventory.lean must pass its own exact-head compilation and named-audit
gate. The new source is an implementation candidate until that observed run
succeeds. A certificate for the old head does not certify this extension.

## New statements

1. Every actual neighborhood Gamma(S) satisfies
   **9 (|S|-1) <= |Gamma(S)|^2**, with truncated natural subtraction.
   Both the integer theorem and the all-real theorem are exported.
2. For every natural m,r with **r <= m** and
   **(r-1)^2 < 9 (m-1)**, `Good m r` holds, hence **r <= f3(m)**.
   This retains the exact integer rounding. In ordinary real notation, for
   m >= 2 it yields at least min(m,ceil(3 sqrt(m-1))) matches.
3. For **m >= 8**, **9 (m-1) <= f3(m)^2**.
   The small cases are already exact from the unchanged ten-point proof.

These are lower bounds, not an exact formula for arbitrary m. In particular
the global estimate alone does not resolve the next full-matching case m=13.
At m=100 it guarantees at least 30 matches; at m=1000, at least 95.

## Actual progression mechanism

Work first at an integer start k. For a subset S of the admissible strides,
partition its actual marks in (k,k+3N) into
L=(k,k+N], M=(k+N,k+2N], R=(k+2N,k+3N). Write l,m,r for their sizes.

For each stride a, the consecutive multiples straddling the first cut give
an injective pair in L x M, so |S| <= lm. At the second cut, let T consist
of the strides whose next multiple lies strictly before k+3N. A missing
crossing forces a=N, so |S| <= |T|+1, while |T| <= mr.

Split M into its lower and upper halves, of sizes i,j with i+j=m. Let u,v
be the first-cut pair, and w,z the second-cut pair. A row with v<w has two
different middle multiples. Consecutive-multiple spacing forces v into
the lower half and w into the upper half. A row with v=w has a unique
middle multiple, and its outer pair (u,z) has difference 2a.

Thus, for three row classes P,Q,C:

- P injects into L x lower(M), so |P| <= li;
- Q injects into upper(M) x R, so |Q| <= jr;
- C injects into L x R, so |C| <= lr;
- T is contained both in P union Q and in (P intersection Q) union C.

The union/intersection cardinal identity therefore gives
**2|T| <= li+jr+lr**. These are statements about the same actual subset and
the same marks. They do not assume an abstract capacity profile is realizable.

Put q=|S|-1, u=max(l,r), v=m, w=min(l,r). The two cuts and the midpoint
inventory imply

```text
q <= vw,       2q <= u(v+w),       |Gamma(S)|=u+v+w.
```

If 2u <= v+w, positivity of
(v+w-2u)(2(v+w)-u) shows 9u(v+w) <= 2(u+v+w)^2.
If v+w <= 2u, use 4vw <= (v+w)^2 and positivity of
(2u-v-w)(2u+5(v+w)).
Both cases give **9q <= |Gamma(S)|^2**.

For real x, k=floor(x) gives an integer-window neighborhood contained in the
actual real-window neighborhood. Strictness is preserved: integer marks above
k lie above x, and marks below k+3N lie below x+3N. The definition
`realNeighbors` is accompanied by a membership iff proving it contains
exactly the admissible real-window marks.

## Partial Hall and rounding

The general finite partial-Hall lemma adds d=m-r common dummy marks to every
row. The full Hall inequality for this enlarged graph is exactly

```text
r <= m-|S|+|Gamma(S)|.
```

After full Hall, at most d matched marks can be dummy, leaving r distinct
genuine rows and marks. The code proves this through the left and right
parts of the image of the injective full matching.

For r >= 10, suppose that displayed inequality fails. Put
a=r-1, d=m-|S|, e=a-d. Then |S|>=1, a=d+e, |Gamma(S)|<=e and a>=9.
Consequently

```text
a^2 = e^2+ad+ed >= |Gamma(S)|^2+9d >= 9(m-1),
```

contradicting the strict square condition. The unchanged ten-point proof
handles the remaining small ranks. No floor-only relaxation is used.

Finally, if m>=11 and f3(m)^2 < 9(m-1), the elementary upper bound f3(m)<=m
allows the rank theorem at r=f3(m)+1, a contradiction. The already exact
cases m=8,9,10 finish the polynomial statement.

## Provenance, controls, and limits

The crossing-pair, midpoint-cover, and outer-pair injection code is adapted
from the user's [Lab PR #130](https://github.com/Svyable/unsolved-math-lab/pull/130),
`research/erdos-650-half-cut/HalfCut.lean` at
`2b6d02a1108ce898a26bfc9c0df38b37adc6b898`. The capped profile lemmas,
opposite-corners energy theorem, and twelve-point conclusions are not
imported. The adapted actual capacities are recompiled in this branch.
The global optimization and exact partial-Hall consequence are the added steps.

The dedicated verifier freshly compiles four files with Lean 4.33.1 and
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. It checks 31 named
reports against the standard logical dependencies and rejects proof escapes.
The previous three source files are byte-for-byte preserved.

`inventory_check.py` independently checks scalar capacities, deficit
payment, and exact integer/half-integer-window graphs. It runs both normally
and with Python optimization, using explicit failures. These regressions do
not prove the universal statements.

Kernel-checked controls record:

- balanced inventories attain equality in the relaxed scalar bound, so these
  capacities alone cannot increase the coefficient nine;
- deleting the one-stride correction already fails for the singleton stride
  at the integer window (1,4), whose marks are {2,3};
- the unrestricted polynomial claim fails at m=2, so its size hypothesis
  is substantive.

A bounded literature check found the original 2N exact formula and the
recorded square-root-six neighborhood lower bound in van Doorn--Li--Tang,
[arXiv:2603.28636v1](https://arxiv.org/abs/2603.28636). It did not establish
priority or a complete absence of equivalent results. This work makes no
historical novelty or priority claim. The original 2N port is not imported.
No merge, registry submission, Palomar action, or change to upstream research
status is part of this draft. AI-assisted.

## Classical exponent route outside this certificate

Katz--Tao, [Theorem 1.1](https://arxiv.org/html/math/9906097v3), bounds the difference projection by N^(11/6) when both coordinate projections and the sum projection have size at most N. A separately reviewed written application of three consecutive multiples and a minimum vertex cover gives **f3(m)^11 >= (m-1)^6**, with truncated natural subtraction. This stronger asymptotic exponent is not formalized here, enters no assumption, and is outside all 31 audits. The present coefficient-three bound is not claimed asymptotically optimal.
