# Arbitrary residue classes in an open 3N window

## Exact statement

Let N be a natural number, let A be a finite subset of {1,...,N} with at most twelve elements, and prescribe an arbitrary natural residue r(a) for every a in A. For every real x >= 1 there are distinct natural numbers b(a), one for every a in A, such that

    x < b(a) < x + 3N
    b(a) = r(a) (mod a).

The residues need not be compatible with one common translation. The Lean declaration is `Erdos650HalfCut.residue_matching_le_twelve`. Its phase form `phase_matching_le_twelve` instead writes `a | b(a) + phase(a)`; choosing `phase(a) = a - r(a) % a` proves the residue form.

**Status at authorship:** complete written proof and Lean source candidate. The executor went offline during implementation, so this new source has not been locally compiled. Dedicated exact-source CI is required before a kernel claim. The older zero-residue theorem through twelve at commit `2b6d02a1108ce898a26bfc9c0df38b37adc6b898` was independently replayed with Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, exit 0, standard axioms. That receipt does not certify this extension.

## Written proof and bridge obligations

Fix a nonnegative integer window start k. For a stride a, write rho=phase(a). At a cut c >= a, let

    q = c + rho - ((c + rho) mod a)
    h = q - rho.

Euclidean remainder gives q <= c+rho < q+a. Since c >= a, q >= rho, so natural subtraction is exact. Therefore h <= c < h+a, and a divides h+rho. Thus h and h+a are the adjacent hits of this prescribed residue class on either side of the cut. Their gap is a, which recovers the stride and gives exactly the same crossing-pair injections as for zero residues.

Every arithmetic step needed by the twelve-point argument transfers:

- A class hit b has successor b+a in the same class.
- Two different hits b<c differ by at least a, because a divides (c+rho)-(b+rho)=c-b.
- A missing second crossing can occur only for a=N and a hit at the excluded right endpoint. For that same class, the two interior cut points are hits. Removing a=N and shifting the first cut left by one gives the same improved endpoint capacity.
- All midpoint, opposite-corner, and distinct-difference arguments depend only on these adjacent hits and their gaps.

For a Hall subset of s strides, use the same three blocks and middle split as in the twelve-point proof. The lower- and upper-middle crossing inventories and single-middle-hit outer pairs satisfy

    s <= l*m,  t <= m*r,  s <= t+1,
    2*t <= l*i + j*r + c,
    t <= l*i+c,  t <= j*r+c,  c <= l*r,
    4*c <= min(l,r)*(l*r-c) + 6*b.

Here i+j=m; b<=m; if the second cut loses one stride then t<=(l-1)*m and b+1=m. The already proved scalar `twelve_profile` excludes l+m+r<s<=12. Hall gives a full matching. Taking k=floor(x) embeds the integer open window in the requested real open window, with both inequalities remaining strict. Finally modular cancellation converts the phase statement to the prescribed-residue statement.

The refactor adds the phase argument to the actual integer Hall proof. It does not assume an abstract Hall condition or import the old twelve-point conclusion as a new phase premise. The original `fScale_three_of_le_twelve` remains a zero-phase specialization.

## Controls

`phase_check.py` constructs the actual residue graphs directly and runs an augmenting-path matching algorithm. It enumerates every subfamily and phase assignment for N<=6 across boundary and shifted starts, and samples 768 deterministic twelve-stride assignments with phases up to 10^9 and real starts. It also checks:

- zero versus shifted phases at strict endpoints;
- invariance when huge multiples of a are added to a phase;
- incompatible classes for moduli 2 and 4, which exclude a common-translation shortcut;
- the failure if distinct strides are replaced by three copies of modulus 10 in (10,40), where only 20 and 30 are eligible.

The two Lean controls are `large_phase_control` and `incompatible_phases_control`. These and both new matching declarations are included in the transitive axiom audit. New controls have been authored but were not run locally during the executor outage.

## Scope and prior art

This extends the exact statement proved in [PR #130](https://github.com/Svyable/unsolved-math-lab/pull/130) at the pinned commit above. The original Hall/crossing methods are donors. The [van Doorn–Li–Tang paper](https://arxiv.org/html/2603.28636v1), especially the introduction and Theorem 4.1, concerns the zero-residue matching problem for interval scales below 3. Its CRT construction does not provide arbitrary incompatible residue assignments for the present twelve-stride statement.

A bounded primary-source search on December 12, 2026 did not find an exact twelve-stride arbitrary-residue duplicate. This is not exhaustive priority clearance. No claim of historical novelty, original #650 resolution, thirteen-stride closure, or registry readiness is made. The full extension remains unverified until exact-source CI succeeds.

## Verification gate

The dedicated workflow checks the exact PR head, runs both Python scripts normally and with `-O`, compiles the Lean file with warnings as errors in two fresh processes, and checks all eleven named axiom reports. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed; an axiom-free report is also accepted. No proof placeholder or computation oracle is allowed.

**THEOREM:** arbitrary residue representatives through twelve, as written and formalized in candidate source.
**FALSIFIER:** repeated stride 10 three times in (10,40); incompatible phases reject an unjustified CRT reduction.
**EXACT WALL:** execution and review of this new Lean source; the unbounded problem and m=13 remain open in this contribution.
