# Sidon rejection witnesses: exact repair and joint insertion

Research toward Erdős #340 and Sidon augmentation. This directory contains an
unconditional finite mechanism, subject to the attached exact-commit build.
It does not resolve #340's growth or difference-set questions or #30.

Read [PROOF.md](PROOF.md) for the backward proof, geometric ownership argument,
exact bridge hypotheses, counterexamples, and remaining wall.

## Exact finite statements

A is a set of natural numbers, Sidon with repetitions allowed in unordered
pair sums; x exceeds every old element. A witness is a normalized triple
(a,b,c) of old elements with b <= c and x+a=b+c.

* Each old element occurs in at most two distinct witnesses.
* The overlap graph has no finite simple cycle.
* The minimum deletions admitting x equal the number of witnesses minus the
  largest matching size. The minimum is attained by distinct old elements.
  The canonical theorem constructs its own complete duplicate-free witness
  enumeration. Its only hypotheses are Sidon and that every old element is below x.
* Every sound list of more than 2t distinct witnesses certifies that t deletions
  cannot admit x. It need not enumerate all witnesses.
* For x<y above A, joint admission after deletion is equivalent to hitting all
  witnesses for both candidates, every cross pair x+a=y+b, and the possible
  singleton satisfying 2x=y+a.
* With reflected deficits R={x-a:a in A}, joint admission is equivalent to
  avoiding d=e+f, d=e+f+(y-x), d=e+(y-x), and d=y-x.

The minimum-cover/matching identity is a general classical combinatorial
mechanism; no novelty is claimed for that identity. The arithmetic ownership,
cycle exclusion, and insertion transport are the formalization developed here.
Bounded-frequency deletion arguments already occur in Sidon research. The
exact forest/matching/repair statement still needs an exhaustive priority audit;
no new-mathematics claim is made by a successful build.

## Certification

Run: `python3 verify.py` with pinned Lean 4.36.0 on PATH.
It builds the named scope twice in fresh directories, fails on warnings,
audits every listed public theorem's transitive axioms against
propext/Classical.choice/Quot.sound, and runs independent exhaustive arithmetic
replays under ordinary Python and Python -O. It writes artifacts/manifest.json
with the exact Git commit and source hashes. No Mathlib dependency is needed.

The workflow is named `Erdős 340 witness bridge`. Only its exact named
commit/run or manifest is evidence of a successful build; earlier drafts
and unrelated repository checks transfer no certification. The workflow
checks out the PR head itself, not an implicit merge commit.

## Falsifiers

* A={1,2,4,8,13}, x=14 has two witnesses but one deletion suffices.
* A={1,2}, x=4,y=5: each insertion succeeds separately, but a cross collision
  prevents joint insertion.
* A={1}, x=2,y=3: the diagonal collision alone prevents joint insertion.
* A={1,5,7,8}, x=9,y=11 has five colored witnesses and matching number two,
  but two deletions suffice. The single-candidate formula cannot be copied
  to the union of witness families.
* A={1,3,8,17}, x=10 has two triple witnesses and matching number one,
  but the true deletion cost is two: the Above hypothesis is essential.
* A={1,2,14,41,95,110,113,119,121}, x=122 realizes a degree-three star:
  components need not be paths.

## Exact remaining wall

A successful one-deletion/two-insertion test does not prove that such an
exchange exists in a short interval for every extremal set. It also changes
a greedy prefix. To improve #340, one must establish a statement about the
original greedy history, not just an admissible edited set. These existence,
uniform-window, and history-transport steps remain open.

Sources read for fidelity:
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/340.lean
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/Basic.lean
- https://www.sciencedirect.com/science/article/pii/S0022314X24001768
- https://arxiv.org/abs/2505.20851 (related extremal deletion/replacement work)
- https://itsdavis.com/solved-conjectures/docs/erdos-kruckeberg-research/ (related bounded-frequency deletion argument)

No parent-conjecture solved status, Palomar registration, or novelty priority
is asserted. The local source uses the full unordered-pair definition,
including equal summands; it does not import the FC greedy implementation.
