# Graph-power sharpness and bounded counterexample checks

## Main result: the best possible leading constant

For a connected finite simple graph G, let p(G) be the number of vertices of a
longest induced path. Fix k≥1. Let M be the set of maximum-degree vertices of
the kth power G^k, assumed to contain at least two vertices. Let

- d be the minimum original G-distance between distinct vertices of M, and
- D be the minimum G^k-distance between distinct vertices of M.

Then
```
p(G) ≥ d+1 ≥ k(D−1)+2.
```
In particular, the leading coefficient k in the power-metric bound cannot be
increased even with an arbitrary fixed subtractive constant. The corresponding
best leading coefficient in the original metric is 1. Both sharpness statements
hold even within trees and even when prescribing whether there is a unique
maximum independent set.

**Lower bound.** A shortest G-path is induced. Also, for any distinct pair
x,y, power distance is ceil(dist_G(x,y)/k). A path in G^k can be replaced edge by
edge with G-walks of length at most k, giving one inequality; jumping along a
shortest G-path in blocks of at most k gives the other. Taking the minimum
preserves the ceiling identity. In particular k(D−1)<d.

**Sharpness.** Take the double broom with spine v₀,…,v_L, where L≥2k+1,
and attach m≥2 private leaves to each end. G is a tree, and its diameter is
L+2, so p=L+3. For k≥2:

- A spine vertex v_i with 0≤i≤k−1 sees exactly i+k other spine vertices
  and the m left leaves in its distance-k ball. The right end is symmetric.
- A spine vertex in neither end region sees no leaves and at most 2k
  other spine vertices.
- A leaf sees k spine vertices and its m−1 sibling leaves. It cannot see
  any leaves at the opposite end.

Since m≥2, the unique two maximizing vertices are v_(k−1),v_(L−k+1),
of power degree 2k−1+m. For k=1 the same maximizer/degree formula follows
directly from the original degrees. Thus d=L−2(k−1), and D=ceil(d/k).
Consequently p=d+2k+1, so for fixed k and L→∞, p/d→1 and p/D→k. This
rules out every larger leading coefficient even with any fixed downward
offset. The additive remainder k(D−1)+2 is **not** claimed optimal for
each k and D.

Every maximum independent set omits both end hubs, because replacing either
hub by all its private leaves strictly increases size. Thus all leaves are
included, and the only choice is on the internal path of order L−1. A path
of odd order has a unique maximum independent set (the spacing bound
forces alternating vertices including both ends); an even path has at
least two (the two parity classes). Taking L along either parity proves
sharpness for either uniqueness value.

### Consequence for already-refuted WOWII #138

Let u be the characteristic function of a unique maximum independent set and
set k=2. For the form p ≥ c(2+u)D, the largest universal multiplier is
**c=2/3**: p≥2D proves it, and the even-L brooms rule out every larger
c. For the alternate form p ≥ c(2+u)d, the largest multiplier is **c=1/3**:
the same proof uses p≥d+1 and the sharp original-metric ratio.

This is a sharp quantitative replacement, **not a first refutation**.
[The primary wording](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=79)
admits two metric readings, and the
[December 2025 FunSearch report](https://github.com/saami783/Funsearch/blob/efbcbb2085515e98d7bf2be8cda0a761b56f387f/conjectures_results/wowII/wowII_counterexample_conjecture_138.pdf)
already refutes both. Our earlier [Lab #4](https://github.com/Svyable/unsolved-math-lab/pull/4)
records an 18-vertex witness, not the sharp constants. Targeted prior-art
searches located the refutation but not this sharp formulation; no priority
claim. The hand proof above supplies the graph argument, Python independently
checks 192 finite instances, and Lean 4.35.0-rc2 checks the arithmetic interface
with standard axioms. None of those Lean declarations claims the graph bridge.

**Restriction that still cannot rescue the conjecture.** [The bipartite construction](HIGH-MIN-DEGREE.md) has arbitrarily large prescribed minimum degree and still forces both sharp constants, with either uniqueness flag. It is a separate hand proof with 24 exact finite replay checks.

## Other lanes: exact negative results and stops

| Target | New search in this round | Result |
|---|---|---|
| WOWII [#189](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean) | All 11,716,571 connected unlabeled 10-vertex graphs; 418,415 meet the degree/even-distance hypothesis. | They all have Hamiltonian paths. Bipartite variant is independently already addressed by [PR #9231](https://github.com/google-deepmind/formal-conjectures/pull/9231); don't duplicate it. |
| WOWII [#199](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean) | Orders 9 and 10, with 12,653 and 233,999 nontraceable survivors. | None meets tree number ≤ connectivity + 2. |
| WOWII [#133](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean) | 142,112 connected C4-free graphs of orders 10–12. | No hit even for the stronger unfloored reading. Graphs with a 4-cycle fall under the elementary radius-plus-one lower bound. |
| Square-metric additive slack | All connected graphs of orders 2–10; 381 have odd d≥3. | None has p=d+1. This does **not** justify an unconditional additive improvement. |

The fixed-seed 40,000-input sample of orders 11–16 uses connected random and
unequal-bag blowup graphs. It yielded no hit for #189, #199 or the square-slack
test. Counts across lanes overlap. Neither the finite scans nor the sample
resolve an open conjecture. The first interesting result from the round is
the uniform sharp replacement for #138, not an announcement about the open
Hamiltonian-path conjectures.

The exact verifier uses subset endpoint DP or memoized DFS for Hamiltonian
paths, induced subgraph edge count for tree order, vertex deletion for
connectivity, and adjacency-extending induced-path search. In a C4-free
graph the open neighborhood is a matching plus isolated vertices, so local
independence equals neighborhood size minus induced edge count. The #133
test uses integer cross-multiplication via the ceiling of the required
rational lower bound. The `evaluated` column in the logs counts survivors
of each lane's filter, not the total number of graphs.

## Replay

```sh
python3 power_brooms.py | diff -u brooms-expected.json -
lean PowerBounds.lean  # Lean 4.35.0-rc2
c++ -O3 -std=c++17 -Wall -Wextra -Werror frontier.cpp -o /tmp/graph-frontier
# geng from nauty 2.9.3
geng -cq 10 | /tmp/graph-frontier 189 | diff -u 189.log -
(for n in 9 10; do geng -cq "$n"; done) | /tmp/graph-frontier 199 | diff -u 199.log -
(for n in 10 11 12; do geng -cfq "$n"; done) | /tmp/graph-frontier 133 | diff -u 133.log -
(for n in 2 3 4 5 6 7 8 9 10; do geng -cq "$n"; done) | /tmp/graph-frontier square-slack | diff -u square.log -
python3 sample.py --seed 381 --batches 40000 | /tmp/graph-frontier 189 | diff -u sample189.log -
python3 sample.py --seed 381 --batches 40000 | /tmp/graph-frontier 199 | diff -u sample199.log -
python3 sample.py --seed 381 --batches 40000 | /tmp/graph-frontier square-slack | diff -u squaresample.log -
```
