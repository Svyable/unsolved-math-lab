# Rainbow cut: a density-conditioned rank-two obstruction

Parent e719648a27c8f02707ffc73d9821bd92a6ddce7e; independent branch
research/sidon-rainbow-cut-20261210. Read the concurrent ownership-matching
and path-rigidity branches at 13c3ad2 and 3727569. Their sparse-realization
barrier rules out an unconditional local ownership prohibition.
This attack instead uses the entire gap-label inventory.

## Exact finite target

Let G be the distinct rank-one gap labels of an integer Sidon set B, and F
the positive differences already owned by the deleted endpoint clusters.
For each integer threshold t, let H_t be the graph on G with edge a,b
(a != b) of color a+b when a+b <= t and a+b is outside G union F.
One may also restrict to the known bulk difference inventory. All actual
consecutive gaps form a rainbow Hamilton path in the unrestricted graph:
the rank-two labels are distinct and avoid G and F.

For a partition P of G into q nonempty classes let c_t(P) count distinct
colors crossing the classes in H_t. Define

    delta(t) = max_P (q - 1 - c_t(P))_+.

The path must cross at least q-1 times, with different colors. Thus the
number of actual rank-two labels above t is at least delta(t). This is
the standard rainbow spanning-tree partition obstruction specialized to
the additive graph (see Suzuki's criterion and Edmonds matroid
intersection, https://arxiv.org/abs/1102.4802). It does not claim novelty
for the graph principle. For a fixed graph, the maximum deficit equals
the number of edges missing from a maximum rainbow forest (by matroid
intersection); that optional optimization equivalence is not formalized.

By integer layer cake, for any threshold T and K >= 0,

    sum_{t=T}^{T+K-1} delta(t)
        <= sum_{d in rank two} (d-T)_+
        <= C_2(T).

The last inequality holds since rank two is a subset of D_2, and all
other terms in the rank transport cost are nonnegative. These are
necessary conditions on actual integer gaps, not continuum pair laws.
The partition can change at every threshold. For minimum-width endpoint
carriers, the written LAG-OWNERSHIP law gives C_2(floor(2.5m))/m^2 -> 1/24.
A sufficient remaining lemma is therefore a uniform lower bound

    liminf m^(-2) sum_{t>=floor(2.5m)} delta(t) > 1/24

over all candidate gap sets with the actual saturation and endpoint
ownership hypotheses. The inequality is a target, not an established
claim; G may depend on m and the endpoints. It would exclude that
restricted saturation regime but not broader carriers or the full
Erdos conjecture. One must not use the actual existence of the path as
an input to a lower-bound argument for delta.

## Finite separation and computation

G={1,2,3,4,7}, available labels {5,6,9,11}. The ordinary Hamilton path
1,4,7,2,3 exists. The partition {1},{3},{2,4,7} has only one crossing
color, 5, when it needs at least two; no rainbow Hamilton path exists.
All 120 permutations were checked, with exactly two ordinary paths.
This separates graph connectivity and palette cardinality from
arithmetic compatibility.

The independent Python replay uses actual Sidon sets anchored at zero,
all partitions of the gap vertices, five thresholds, and a restricted
palette of actual cheap rank-two labels. It is a consistency test of
the finite inequalities, not a search over hypothetical saturators.
The final asymptotic lower bound has not been tested or proved.
Further work should optimize delta(t) on actual endpoint-owned
complements and candidate gap inventories, using matroid intersection
rather than enumerating partitions on large graphs.

## Certification scope

Lean 4.35.0-rc2, standalone core import, warning-as-error and axiom
audit in sidon-cut-capacity.yml. The initial CI on bcaebca rejected
the unscoped sublist notation; replaced it by List.Sublist, and added
the actual threshold and layer-cake bridge. CI results are
commit-specific. The finite class/edge argument and scalar layer cake
are separate from the unformalized extraction of gap labels from the
full formal-conjectures statement. No external submission or solved
status.

## Finite usefulness test: the cut-only attack is weak

A second replay (rainbow-cut-density-test.py) uses the entire candidate
palette (all pair sums <=t not in G or F), instead of conditioning on
the actual rank-two labels. Enumerate 6,936 Sidon rulers anchored at zero
with last mark <=25, 11,582 endpoint/middle splits (one or two marks at
each end, at least three in the middle), and 19,166 thresholds starting
at floor(2.5 sqrt(span+1)). Compare the maximum partition deficit to the
scalar palette deficit (|G|-1 - number of cheap colors)_+.

Only 2 thresholds, in 2 splits, strictly improve the scalar deficit;
both have positive cut deficit when the scalar deficit is zero. Example
A=(0,1,11,16,19,23,25), middle=(1,11,16,19,23),
gaps=(10,5,3,4), F empty, t=12. Exactly one long rank-two label is
forced by the partition, not by total color count.

This is a negative result for the practical strength of the rank-two
cut relaxation in this small, nonasymptotic test. It does not prove
asymptotic weakness. Do not present this cut as a solution. Before
investing in a larger matroid solver, target the additional coupling of
rank two to rank three (the two consecutive edges share their middle
gap, so the rank-three label is their color sum minus that gap).
