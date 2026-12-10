# Middle-fill forcing: the atoms are expensive to install

Status: **computation + written argument only.** No new bound is claimed,
nothing is Lean-checked, nothing is submitted. Backward Method 7
(inverse middle-fill), Dec 10 2026. Follows the PR #33 / #38 / #40 /
sweep-3 pattern. See [UNIFORM-BULK-INVERSE.md](UNIFORM-BULK-INVERSE.md)
(b6074f8), [BULK-CLUSTER-BUDGET.md](BULK-CLUSTER-BUDGET.md) (e3c1f8a),
[MIDDLE-MULTISCALE.md](MIDDLE-MULTISCALE.md) (4fa8a61),
[BOUNDARY-RENEWAL-INVERSE.md](BOUNDARY-RENEWAL-INVERSE.md) (377f85d),
[ENDPOINT-REALIZABILITY.md](ENDPOINT-REALIZABILITY.md) (8563c26).

## Verdict: OPEN — but the forcing is reduced to one lemma

The forcing mechanism (one bad M-window forced by the two crowded ends
+ the short-distance constraints) is **not exhibited**. What landed:

1. **Atom-shadow lemma (proved).** No pair outside an endpoint atom
   may use an atom difference — the translate test, generalised to
   cross pairs. (§1)
2. **Installation price tag (exact lower bound + greedy measurement).**
   Installing the two atoms into a near-maximal set costs
   **>= 0.20 sqrt(N) removed points** (covering lower bound, exact),
   greedy achieves 0.57 sqrt(N) at N = 10^4. The damage is Theta(sqrt(N)),
   not o(sqrt(N)): the atoms cannot be grafted onto an extremal set
   for free. (§2)
3. **The refill is builder-limited (null result, recorded).** After
   removing ~0.58 sqrt(N) points, the joint annealer refills to
   ~0.65 sqrt(N) whether the removal was surgical or random (atoms
   cost -0.02 sqrt(N) vs control). This does NOT establish forcing:
   the annealer cannot beat greedy's ceiling at any start, so the
   refill shortfall is a builder limit, not an obstruction. (§3)
4. **The remaining open lemma is named** (complementary fit): the
   atoms fit into a bulk only if the bulk's difference set is
   perfectly complementary to the atoms' cross-differences — a
   condition uniformity + coverage should forbid, but no proof is
   given. That lemma is the forcing mechanism's missing half. (§4)

The partial-sum tiling argument (§5) is the written skeleton for
that lemma: the bulk's gap sequence must tile [1, M] at every scale
simultaneously, and the atoms' shadow removes the small-scale tiles.

## 1. The atom shadow (proved)

Let A be Sidon in [1, N] and A_L, A_R subsets (the endpoint atoms),
with D_L, D_R their positive difference sets.

**Lemma (shadow).** If x < y are points of A not both in A_L, then
y - x is not in D_L. Likewise for A_R.

*Proof.* Suppose y - x = a' - a with a < a' in A_L. Then
y - a' = x - a, so the pairs {x, a} and {y, a'} have the same
positive difference |x - a| = |y - a'|. They are distinct pairs
unless {x, a} = {y, a'}; with x < y and a < a' that forces
x = a', a = y or x = a, a' = y, i.e. x, y in A_L (the degenerate
cases x = a or y = a' give the same). This contradicts the
hypothesis, and Sidon-ness forbids two distinct pairs sharing a
difference. ∎

**Corollary.** Every difference of A except the atom-internal ones
avoids D = D_L ∪ D_R: middle–middle, atom–middle, tail–middle and
tail–tail pairs alike. In particular Δ(M) ∩ D = ∅ (sweep 3's
translate test) and no cross pair may realise an atom difference.
Verified in every set built here: the translate test passes
(`forbidden_used = 0`) in all surgery/control rows.

Consequence used in §2: in a near-maximal set B, whose difference
set covers ~half of [1, N], the atoms' ~sqrt(2) N^{3/4} cross
differences collide with B's differences at rate ~1/2.

## 2. Installation price tag

**Setup (surgery).** Base set: the Singer-native set A, |A| ~ sqrt(N)
(holes 0.10–0.31 sqrt(N) at the largest scale, windows uniform to the
Poisson floor — sweep 3). Atoms L, R: joint greedy rulers, w =
round(N^{1/4}/sqrt(2)) points per end, strip width S = 3 w^2.
Clear the strips of Singer points, then install L ∪ R, removing A1
points greedily (at each step, the A1 point occurring in the most
repeated differences) until the union is Sidon.

**Lemma (covering lower bound, exact).** Let R be the set of
differences realised >= 2 times in A1 ∪ L ∪ R, and for a point v let
coverage(v) = #{d in R : v occurs in a realising pair of d}. Then any
installation of the atoms must remove >= |R| / max_v coverage(v)
points of A1.

*Proof.* Every d in R needs >= 1 removed point among the points of
its realising pairs (removing a point from one realisation leaves the
other as the unique one; atom points cannot be removed). One removed
point covers at most max_v coverage(v) diffs. ∎

**Measured (surgery.py, exact integer arithmetic):**

| N | w | \|D\| | repeated diffs \|R\| | max coverage | lower bound | greedy removed | size after install |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10^4 | 7 | 42 | 675 | 34 | **20 (0.20 sqrt(N))** | **57 (0.57 sqrt(N))** | 54 (Singer 98) |
| 65536 | 11 | 110 | 2792 | 47 | **60 (0.23 sqrt(N))** | **158 (0.62 sqrt(N))** | 116 (Singer 252) |

The lower bound is Theta(sqrt(N)) at both N (0.20, 0.23 sqrt(N));
the greedy installation is 0.57, 0.62 sqrt(N). The gap between the
bound and greedy is real (greedy may over-remove), but the floor is
already macroscopic: installing the atoms into an extremal set costs
a positive fraction of sqrt(N) points, not o(sqrt(N)).

Heuristic scaling behind the numbers: the atoms' cross differences
against B number 2w|B| ~ sqrt(2) N^{3/4}; B's difference set has
density ~1/2 in [1, N], so ~0.7 N^{3/4} of them collide; each removed
point covers ~2 N^{1/4} repeated diffs; hence a bound ~0.35 sqrt(N).
The measured 0.20 sqrt(N) is the same order.

**Scope (honest).** This prices a construction path — installing
atoms into an existing extremal set — not the hypothetical saturating
set itself, which is not built by surgery. It does not prove that no
set with atoms + near-maximal size exists. It says: any route that
passes through an extremal set pays Theta(sqrt(N)) points, and the
refund (refill) is the open step (§3–§4).

## 3. The refill is builder-limited (null result)

After installation (size 54 at N = 10^4), refill by greedy top-up +
joint annealing (fixed atoms; objective = worst M-window deviation
+ size shortfall vs Singer size + full-coverage holes; exact Sidon
maintenance, drop-1-add-2 growth moves) recovers to 66
(shortfall 0.32 sqrt(N) vs Singer). The control — remove the same
number of points (58) at RANDOM positions from Singer, refill
identically — recovers to 64 (shortfall 0.34 sqrt(N)). **Atoms cost
-0.02 sqrt(N) against the control**: the surgery refills to
essentially the same size as random damage.

Reading: the refill annealer has a ceiling ~0.65 sqrt(N) at N = 10^4
and ~0.51 sqrt(N) at N = 65536 (surgery 130, control 129, vs
Singer 252; greedy-left alone is 134 there) at every start, so the
refill shortfall measures the builder, not the atoms. No forcing
conclusion may be drawn from the refill numbers. The annealer is kept
in the repo (`middle_fill_forcing.py`) as the measurement instrument;
its ceiling is a recorded builder limit.

| N | surgery+refill | control+refill | atoms cost |
|---:|---:|---:|---:|
| 10^4 | 66 (shortfall 0.32 sqrt(N)) | 64 (0.34) | -0.02 sqrt(N) |
| 65536 | 130 (shortfall 0.48 sqrt(N)) | 129 (0.48) | -0.004 sqrt(N) |

## 4. The missing lemma (named)

**Lemma (complementary fit — OPEN).** Let B be a Sidon set of size
sqrt(N) + O(N^{1/4}) whose difference set is near-complete on
[1, M] and whose M-windows are uniform (the necessary conditions
from the uniform-bulk inverse + bulk budget). Let L, R be atom
rulers as above. Then the atoms' cross differences against B cannot
all avoid Δ(B): some cross difference collides with a difference of
B, unless B's difference set is perfectly complementary to the
atoms' cross differences on the relevant scales — and uniformity +
coverage forbid that complementarity.

Why it should hold (heuristic count): the cross differences are
~sqrt(2) N^{3/4} values spread over [1, N]; Δ(B) has density ~1/2;
a uniform B cannot correlate its difference set with the atoms'
cross differences strongly enough to dodge ~0.7 N^{3/4} expected
collisions. Turning the count into a proof needs a discrepancy /
second-moment argument for the cross-difference distribution of a
uniform set — that argument does not exist yet. Proving it closes
the forcing: the atoms force >= c sqrt(N) installation damage with
no refund (the refill would have to re-create the same
complementarity), hence a bad M-window (a gap of width delta*M, or
a window count off by delta*N^{1/4}), hence defect >= 15 delta^5 /
2048 by the uniform-bulk quantitative test, hence a coefficient
drop via the three-defect identity.

## 5. Partial-sum tiling (written skeleton for §4)

Write the middle as gaps g_1, ..., g_{n-1} (n ~ sqrt(N)). Every pair
difference is a j-sum (sum of j consecutive gaps) for some j, and
Sidon-ness is exactly: all j-sums, for all j, are distinct. Near-
complete short coverage says the middle's pairs must nearly supply
every scale: at each scale s, with supply(s) = # middle-internal
pairs at distance <= s and demand(s) = s - |D ∩ [1, s]| (the values
in [1, s] the middle must realise — the atoms take D, cross pairs
contribute o(s)), the ratio supply/demand must stay ~1 at every
scale for the bulk-budget bar (holes = o(sqrt(N))) to hold.

**Measured (pair-deficit diagnostic, exact):**

| N | family | supply/demand by scale s |
|---:|---|---|
| 10^4 | Singer-native (own D) | 1.00, 0.97, 0.93, 0.85 |
| 10^4 | greedy atoms | 0.66, 0.59, 0.49, 0.41 |
| 65536 | Singer-native (own D) | 0.99, 0.98, 0.96, 0.94 |
| 65536 | greedy atoms | 0.62, 0.51, 0.44, 0.38 |

(Singer-native scales: s = sqrt(N), 2 sqrt(N), 4 sqrt(N), 8 sqrt(N).)
A near-maximal middle tiles every scale (ratio ~1); an
endpoints-first middle under-supplies pairs at every scale, and the
ratio FALLS with s — a forced hole count growing with scale. The
tiling failure is the shape the forcing must take: at some scale the
middle cannot supply the pairs coverage demands, so either holes
appear (D-defect) or the middle must crowd somewhere (bad window).
This section is heuristic: the diagnostic is measured, the tiling
demand is stated, no tiling impossibility is proved. (An earlier
j-sum-interval version of this diagnostic was miscalibrated — its
target intervals assumed gaps exceed s_0, which fails when the atoms
are wider than minimal — and was replaced by the pair-deficit
version above; the miscalibration is recorded here so it is not
re-derived.)

## 6. What was tried and killed

- **Blind joint annealing from greedy starts** (`middle_fill_forcing.py`):
  stalls at ~0.65 sqrt(N) at every N; the asymptotic target exceeds
  the finite-N maximum, and greedy sets are maximal, so single-point
  moves cannot grow them. Drop-1-add-2 moves help only marginally
  (+1–2 points per 20k steps). Builder limit, not an obstruction.
- **Singer surgery as a construction (option (b))**: fails — after
  installation + refill the set is at 0.66 sqrt(N), far from
  near-full. But the control shows the same ceiling for random
  damage, so this kills the surgery path only, not the existence
  question.
- **Endpoint-ownership counting at admissible h** (sweep 3's
  heuristic lemma): the cross-pair count is (h/M) Theta(sqrt(N)) =
  o(sqrt(N)) for admissible h = o(M); the Theta(sqrt(N)) count needs
  h ~ M, where the bulk-budget bar does not apply. The lemma as
  stated is not the forcing mechanism; the moat escape it names is
  closed by the uniform-bulk inverse only at fixed-fraction scales.
  Recorded so the next attempt does not re-derive it.

## 7. Reproduction

```
python3 surgery.py 10000,65536 30000 surgery_results.json
python3 middle_fill_forcing.py 10000,65536,250000 30000 middle_fill_forcing_results.json
```

All Sidon verdicts are exact integer arithmetic (brute-force
`check_sidon` on every final set; numpy bool/int masks are exact
0/1 difference masks). `surgery.py` reuses `singer_set`,
`build_endpoints`, `holes_at_scales` from `middle_multiscale.py`
(sweep 3). No Lean build was attempted (BUILD-LOCK protocol: no
full lake build; nothing here needs one). No flagged content
touched; no Palomar; no upstream fc PRs; nothing merged.

## 8. Next steps (ranked)

1. **Complementary-fit lemma (§4).** The one lemma that flips it:
   prove the atoms' cross differences against a uniform near-
   complete bulk must collide. Discrepancy / second-moment route.
2. **Exact gap-sequence search.** Backtracking over gap sequences
   with the tiling constraints (§5) as pruning — a finite
   falsification test for the tiling at small N.
3. **Stronger refill.** A builder that can refill a damaged Singer
   set to ~sqrt(N) would separate builder weakness from obstruction
   and decide whether the installation price tag is the whole story.
