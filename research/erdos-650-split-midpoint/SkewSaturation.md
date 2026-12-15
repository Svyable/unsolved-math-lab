# Skew thirteen-stride saturation obstructions

**Status: complete written arguments, independently reviewed; not yet formalized.**

These exclude the actual profiles

- (t,l,m,r,i,j,c)=(13,4,4,4,1,3,10);
- (t,l,m,r,i,j,c)=(13,4,4,4,3,1,10).

Use the same actual crossing and intermediate-multiple closure hypotheses as
[the symmetric obstruction](SymmetricSaturation.md), now with the indicated
one-plus-three split of the four middle marks. The proofs use arithmetic
progressions with their actual intermediate marks. Scalar feasibility alone
does not supply that closure.

## The one-plus-three case

Write Lo={α}, Hi={γ<δ<ε}, with α<γ. There are three multiple-middle-hit
rows D. The lower crossing grid has four cells and the upper crossing grid
has twelve cells. If C₀,C₁ are the lower and upper single-hit rows, their
crossing injections give |C₀|+3≤4 and |C₁|+3≤12. Since |C₀|+|C₁|=10,
these are equalities: |C₀|=1, |C₁|=9, and both grids are saturated.

All three D rows start at α. Their distinct strides give distinct immediate
successors in M above α, so these successors exhaust γ,δ,ε.

Full upper-grid injectivity forbids any right-mark difference equal to any
positive difference of two upper-middle marks. Indeed, if w₂-w₁=y₂-y₁,
the different cells (w₁,y₁) and (w₂,y₂) have equal stride.

### Only three shapes of multiple-hit cells

List R={y₁<y₂<y₃<y₄}. For an upper-grid cell (w,y), the immediate previous
multiple is 2w-y. On a D row this belongs to M; on a single-hit row it
belongs to L.

Decreasing y or increasing w makes the predecessor larger. A corresponding
saturated cell therefore remains multiple-hit whenever the original one
was multiple-hit: it cannot have its predecessor below every middle mark.

Thus the D cells form initial segments in the R order, with nondecreasing
counts in rows γ,δ,ε. Their total is three. The only count patterns are
(0,0,3), (0,1,2), and (1,1,1).

### Pattern (0,0,3)

The three D rows start at α and have the same last middle mark ε.
Let T=ε-α>0. Their strides are distinct, so the integer numbers of steps
from α to ε are distinct. Every intervening multiple belongs to the
four-element middle inventory; these step counts are therefore exactly
1,2,3.

The union of the corresponding progressions contains the five distinct
middle marks

$$
\alpha,\quad \alpha+T/3,\quad \alpha+T/2,\quad
\alpha+2T/3,\quad \alpha+T.
$$

This contradicts |M|=4. The displayed fractions identify actual marks
because the corresponding step counts occur.

### Pattern (1,1,1)

The three D cells are (γ,y₁), (δ,y₁), and (ε,y₁). Their rows all start at
α and have the same next right mark y₁. Put T=y₁-α>0.

The numbers of steps from α to y₁ are distinct integers between two
and four: each row has at least two middle marks, and at most four.
They are therefore exactly 2,3,4.

The union of their middle marks contains

$$
\alpha,\quad \alpha+T/4,\quad \alpha+T/3,\quad
\alpha+T/2,\quad \alpha+2T/3,\quad \alpha+3T/4.
$$

These six distinct marks contradict |M|=4.

### Pattern (0,1,2)

The D cells are (δ,y₁), (ε,y₁), and (ε,y₂).
Let their strides be

$$
a=y_1-\delta,\qquad b=y_1-\varepsilon,\qquad c=y_2-\varepsilon.
$$

Then a>b and c>b. The first successors of the three D rows exhaust
γ,δ,ε, so their strides are the three distinct values
γ-α, δ-α, ε-α. The smallest, b, equals γ-α.

The a-row has last middle mark δ, hence α+a≤δ.
It follows that a=δ-α and the remaining stride c=ε-α.
Consequently

$$
y_1=2\delta-\alpha=\varepsilon+\gamma-\alpha,
\qquad y_2=2\varepsilon-\alpha.
$$

Thus y₂-y₁=ε-γ, a forbidden right-mark difference for the saturated
upper crossing grid.

All three possible D patterns are impossible.

## The reflected three-plus-one case

Choose C larger than every mark and reflect each crossing row by

$$
(u,v,w,z)\longmapsto(C-z,\ C-w,\ C-v,\ C-u).
$$

Exchange L with the reflected R and exchange Lo with the reflected Hi.
The positive stride, endpoint ordering, number of rows, crossing
injectivity, and intermediate-progression closure are preserved.
The one-plus-three obstruction therefore applies.

This is reflection of the explicit abstract progression data. It does not
claim that reflected marks remain zero-residue multiples of their strides;
the proof uses only consecutive differences and intermediate closure.
It also does not depend on a convention for assigning a numeric half-cut
boundary after reflection.

## Certification boundary

The actual-profile transport and the three finite case arguments remain
to be formalized in Lean. These two exclusions, and the symmetric
two-plus-two exclusion, are written arithmetic consequences beyond the
scalar checker. They must not be promoted to a kernel-certified profile
count before that transport and formalization are checked.
