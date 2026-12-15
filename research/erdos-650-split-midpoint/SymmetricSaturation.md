# The symmetric thirteen-stride profile cannot saturate both crossing grids

**Status: complete written argument, independently reviewed; not yet formalized.**
This excludes the actual arithmetic profile
(t,l,m,r,i,j,c) = (13,4,4,4,2,2,10).
It does not change the scalar relaxation, whose surviving-profile control remains correct.
It does not prove f₃(13)=13.

## Exact crossing hypotheses

Let S consist of thirteen distinct positive strides. Each row a has consecutive
first-cut marks u(a), v(a)=u(a)+a and consecutive second-cut marks
w(a), z(a)=w(a)+a. Assume:

- u(a) belongs to a four-element left inventory L; z(a) belongs to a
  four-element right inventory R.
- v(a) ≤ w(a) belong to the four-element middle inventory
  M={α<β<γ<δ}; every left mark is below M and every right mark is above M.
- w(a)-v(a) is a nonnegative multiple of a, and every intermediate
  multiple from v(a) through w(a) belongs to M.
- If v(a)<w(a), the first middle mark belongs to Lo={α,β} and the last
  belongs to Hi={γ,δ}.
- Exactly ten rows have v(a)=w(a).

These are the actual crossing properties supplied by the parent construction
for the named profile. In particular, t=13 means every second-cut successor
lies inside the strict outer window. Intermediate-multiple closure refers
to the actual arithmetic rows, not a separately chosen grid model.

Let C₀ be the single-middle-hit rows with v=w in Lo and C₁ the single-hit
rows with v=w in Hi. Let A be the multiple-middle-hit rows, so |A|=3.
The first-crossing map injects C₀∪A into L×Lo; the second-crossing map
injects C₁∪A into Hi×R. A crossing pair determines its stride by its
endpoint difference, so these maps are injective.

Both grids have eight cells. Therefore |C₀|≤5 and |C₁|≤5. Their sum is
ten, hence both sizes equal five and both injections are bijections.

## Saturation forbids two particular differences

Write L={x₁<x₂<x₃<x₄}, Δ=β-α>0, and E=δ-γ>0.

No two L marks differ by Δ. Otherwise the two distinct cells
(x,α) and (x+Δ,β) have the same stride α-x. Saturation realizes both
cells, contradicting the distinctness of the row strides.

Likewise no two R marks differ by E: cells (γ,y) and (δ,y+E)
would have the same stride y-γ.

These exclusions use the same two fully occupied crossing grids.

## Five lower single-hit cells have only two possible shapes

For a cell (x,v) of L×Lo the immediate next multiple is 2v-x.
If its row belongs to C₀, this next mark is its right successor and lies
above every middle mark.

Decreasing x or increasing v within Lo makes the next multiple larger.
The resulting cell exists by saturation. It cannot belong to a multiple-hit
row, whose immediate next multiple must still belong to M; consequently
it also belongs to C₀.

Thus in each Lo column the C₀ cells occupy an initial segment of
x₁,...,x₄, and the β column contains at least as many as the α column.
Five cells allow exactly the column-count pairs (1,4) and (2,3).

## Case (1,4)

The three multiple-hit first cells are
(x₂,α), (x₃,α), and (x₄,α).
Their distinct immediate successors 2α-xᵢ belong to M above α.
They therefore exhaust β,γ,δ.

The row whose immediate successor is β has stride Δ. Its last middle
mark belongs to Hi, so the next multiple α+2Δ is also a middle mark.
It follows that both β and α+2Δ occur among the three immediate
successors just listed.

Their corresponding left marks are α-Δ and α-2Δ.
Both belong to L and differ by Δ, contradicting first-grid injectivity.

## Case (2,3)

The three multiple-hit first cells are
(x₃,α), (x₄,α), and (x₄,β).

Focus on the last two. Their strides are
b=α-x₄ and c=β-x₄=b+Δ.
Put G=γ-β>0.
Their immediate successors must still be middle marks, giving

$$
b\in\{\Delta,\Delta+G,\Delta+G+E\},
\qquad c\in\{G,G+E\}.
$$

Since c=b+Δ, the largest possible b is impossible.

If b=Δ+G, then c=2Δ+G must equal G+E, hence E=2Δ.
There is a C₀ cell at α, for example (x₁,α), and its companion
(x₁,β) is also C₀ by the monotonicity just proved.
Their right successors 2α-x₁ and 2β-x₁ differ by 2Δ=E.
This contradicts second-grid injectivity.

The remaining possibility is b=Δ and c=2Δ.
The b-row passes through α and β and has its last middle mark in Hi,
so α+2Δ belongs to Hi.
The c-row has immediate successor β+c=α+3Δ, also in Hi.
Since Hi has exactly two marks,

$$
\gamma=\alpha+2\Delta,\qquad
\delta=\alpha+3\Delta,\qquad E=\Delta.
$$

The b-row continues through γ and δ and has right successor α+4Δ.
The c-row runs from β to δ and has right successor α+5Δ.
Both successors belong to R, by the actual crossing hypotheses.
Their difference is Δ=E, again contradicting second-grid injectivity.

Both possible shapes are impossible.

## Bridge ledger

| Step | Evidence |
| --- | --- |
| Scalar split-energy elimination of nineteen profiles | Separate Lean candidate and exact checker in this directory |
| Symmetric profile satisfies the scalar relaxation | Retained scalar negative-control declaration |
| Actual crossings give arithmetic closure and half-cut locations | Parent construction; explicit hypotheses above |
| Saturation from eight cells and five single-hit rows per half | Written finite injection/count argument above |
| Saturation plus arithmetic closure excludes the symmetric profile | Complete written case argument above; independently reviewed |
| Lean transport of actual Hall data into this obstruction | Missing |
| Lean formalization of the saturation and case argument | Missing |
| Exclusion of every remaining thirteen-stride profile | Missing |

The exact scalar checker still reports 51→32. The new argument removes
one actual geometric possibility beyond that scalar calculation, but it
does not justify claiming a kernel-certified 31-profile frontier.

The parent twelve-point theorem is pinned at
[2b6d02a1108ce898a26bfc9c0df38b37adc6b898](https://github.com/Svyable/unsolved-math-lab/commit/2b6d02a1108ce898a26bfc9c0df38b37adc6b898).
This note is independently written research from this turn; historical
priority has not been certified.
