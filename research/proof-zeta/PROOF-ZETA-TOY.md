# PROOF-ZETA TOY — Sven's first-meeting counting function, formalized and tested

**Front 3, Definition-First Bridge program. Date: Dec 10, 2026.**
**Status: SPEC + miniature computation. Nothing here is proved unless marked.**
**Verdict: UNLOCKS (qualified) — as a coverage certificate with a pointer;
KILLED as a locator. See §5 for the exact boundary.**

## 0. What changed

The first brief asked for a toy of my own choosing (I had started an S3
Cayley-graph / Ihara-zeta toy; dropped, no verdict, when the brief changed).
Sven wrote the first toy himself (Dec 10, 06:36 CT). This note takes his toy
as the definition, formalizes it, and tests what extension would make it say
more. Do not re-derive the toy from scratch — it is his.

## 1. The definition (Sven's toy, taken as spec)

Bridge problem B(z): the orbits of `z` and `6z+1` under the Collatz map `T`
eventually meet. Count the **first meeting on each disjoint progression**,
not every proof padded by a common tail. Its finite zeta-style sum tells
exactly what the search covered — and it does **not** tell where the
remaining proofs are. The toy's sum is a coverage certificate, not a locator.

Formalization (`ProofZetaToy.lean`, core Lean only, elaborates exit 0 with
5 sorry-marked stated lemmas; `proof_zeta_toy.py` is the runnable miniature):

- A class is a residue class `r mod 2^m`. An affine family is a class on
  which the meeting is proved by an exact affine identity
  `T^i(z) = T^j(6z+1)` holding for the whole class.
- `firstMeeting(r)` = least depth `d = i+j` of an identity covering `r`
  (one count per class, at its first meeting — common-tail padding excluded
  by construction).
- Finite zeta-style sum: `S = Σ_{covered c} 2^{-d(c)}`.
- Probe residual: for an uncovered class, take its representative's first
  numeric meeting `(i, j)` and classify it by clock status — on-clock if
  the two affine slopes match, off-clock otherwise.

Sven's instance (as reported Dec 10, 06:36 CT; writeup not found, see §6):
106-bridge extension — 123 disjoint affine families, each proving an orbit
meeting for an entire infinite progression, all 124 declarations axiom-audit
clean including the smaller-orbit induction — the search covered **259 of
65,536** parameter classes at this depth. The toy's sum on that search is a
coverage certificate for 259/65,536 classes.

## 2. Fingerprints (DZ discipline — what the object must DO)

| # | Fingerprint | Verdict |
|---|---|---|
| PZ1 | S certifies exactly the covered count / depth histogram | HOLDS (miniature, §3) |
| PZ2 | S is blind to location (function of the depth multiset only) | HOLDS — locator killed |
| PZ3 | CLOCK: every affine identity has `j = i+1` (equal slopes force equal powers of 2, hence equal step counts); search space is equal-clock only unless representation or pair changes | HOLDS (miniature: 214/214) |
| PZ4 | Shape/intercept residual: "shape matches, intercept fails" at fixed depth | VACUOUS — killed as an extension (proved, §4) |
| PZ5 | Probe residual points: on-clock classes carry an explicit branch to deepen; off-clock classes the residual is silent on (NOT proven uncoverable) | HOLDS — the extension that points (§4) |
| PZ6 | ESCAPE: S inherits the zeta's blindness to escape; paired escape detector is an open construction | GAP RECORDED, not claimed (§4) |

T-CIRC check: no admissibility clause restates what is to be proved.
`firstMeeting` is computed from the identities, not assumed. The spec does
not prove any bridge meeting.

## 3. The miniature (same structure, smaller scale)

Classes mod `2^10` (1,024), depths `i ≤ 10` (`proof_zeta_toy.py`, exact
rational arithmetic):

- **K1 CLOCK:** 214 identities found, **0** with `j ≠ i+1`. Depths present:
  `(6,7), (7,8), (8,9), (9,10), (10,11)`. The clock constraint holds in
  the miniature exactly as Sven stated it: equal slopes give
  `3^a/2^i = 6·3^b/2^j`, i.e. `2^(j-i-1) = 3^(b-a+1)`, forcing `j = i+1`,
  `b = a−1`. Unequal-clock hunting on these affine families cannot buy
  anything; any counting function or extension over them inherits
  equal-clock-only.
- **K2 COVERAGE:** 66/1,024 classes covered (6.45%). First-meeting depth
  histogram `{13:16, 15:16, 17:12, 19:12, 21:10}`. `S = 2685/1048576 ≈
  0.002561`. The sum certifies exactly this histogram.
- **K3 BLINDNESS:** `S` recomputed from the histogram alone is identical.
  Any two searches with the same depth histogram give the same `S`,
  whatever the uncovered classes are. `S` carries zero bits about location.
- **K4 RESIDUAL:** 958 uncovered classes split by probe-meeting clock
  status: **60 on-clock** (first probe meeting depths 23–67, mean 32.1),
  **897 off-clock** (depths 6–197, mean 73.5), 1 with no numeric meeting in
  400 steps. The 60 on-clock classes are "one intercept away" — the next
  search deepens along their meeting branch (parity-vector extensions of
  the probe meeting), at depths 23–67, beyond the covered identities'
  depths 13–21. The residual is silent on the 897, which it does **not**
  prove uncoverable.
- **K5 ESCAPE:** 957 of the 958 uncovered classes meet numerically within
  400 steps — the proof exists, uncertified — and 1 does not. `S` gives 0
  for both kinds. The sum cannot distinguish "uncovered, coverable deeper"
  from "never meets".

## 4. The extension question: what points, what is vacuous, what is open

**Killed: the shape/intercept residual.** I first defined `ob(c)` = deepest
depth whose identity *shape* (parity vector) matches class `c`, intercept
aside. It is identically −1 for every uncovered class — and that is a
theorem, not a bug: at fixed depth the parity-vector pair **is** the class
(`mod 2^i`), and an identity at depth `i` covers that whole class. So
"shape matches, intercept fails" can never occur. Any extension of the
form "reweight the sum by how close the shape got" is dead on arrival in
this search space. (Spec: `shape_vacuous` in `ProofZetaToy.lean`.)

**Points: the probe residual.** It escapes the blindness lemma by
construction: it imports new data the sum does not contain — the
representative's numeric meeting and its clock status. It does not locate
proofs; it prioritizes the next search: 60 classes with explicit branches
to deepen, 897 it says nothing about. That is pointing, not locating, and
the distinction is the honest boundary of this front.

**Open: the escape detector.** The sum inherits the zeta's blindness to
escape (Sven, Dec 10): bolting an infinite chain onto the map does not
change it, and a never-meeting class contributes 0 exactly like a
coverable-deeper class (PZ6, spec: `escape_blindness`). The paired
detector would be a **separation certificate**: a modulus `m` and disjoint
residue sets such that the two orbits are confined to them for all time
(e.g. the orbits' residue classes mod `m` never coincide after any number
of steps). No such certificate is constructed here — its exact shape is
stated so the next burner can attempt it, not claimed.

## 5. Verdict

**UNLOCKS (qualified).** The object says two real things on the toy case:

1. **The sum certifies coverage, exactly.** `S` is the depth histogram
   (PZ1), verified in the miniature, and its blindness is proved as a
   lemma (PZ2): it cannot locate, and no reweighting of the same sum can.
   Sven's toy as stated — coverage certificate, not locator — is confirmed,
   not overturned.
2. **The probe residual points at the next search.** It partitions the
   uncovered classes into 60 to deepen along explicit branches and 897 it
   is silent on. That is a genuine pointer: it tells the search where
   deepening can work, under the clock constraint (equal-clock only).

Killed with reasons: the sum as a locator (PZ2); the shape/intercept
residual (PZ4, vacuous by shape==class); unequal-clock hunting on these
families (PZ3). Open, not claimed: the escape detector (PZ6).

## 6. Sven's toy writeup: NOT FOUND

Searched: broad `grep` over `~/workspace/collatz*` and `~/workspace`
(killed by the cell before finishing; partial hits were all older
PP-0008/bridge files); `gh search code "106"` in `Svyable/collatz`
(empty); `Svyable/collatz` recent commits (latest merges are #18
rank-paid connectivity and #8 profile214 affine coalescence — no
106-bridge); local `~/workspace/collatz/pp0008-cert/BRIDGE.md` (the older
second-meeting pin, not the 106-bridge). The writeup was likely written
Dec 10 ~06:36 CT, after the last local sync, in a location not yet synced
(possibly a `Svyable/collatz` branch or Sven's notes). Proceeded from the
brief's description as instructed; the numbers in §1 are as reported by
Sven, not independently verified. If the file surfaces, the check to run
is: do the 123 families' first-meeting depths reproduce 259/65,536 under
`firstMeeting` as specified here?

## 7. Files

- `research/proof-zeta/ProofZetaToy.lean` — the spec (core Lean only,
  elaborates exit 0, 5 sorry-marked stated lemmas, 0 errors).
- `research/proof-zeta/proof_zeta_toy.py` — the miniature (exact arithmetic,
  reproduces all numbers in §3).
- `research/proof-zeta/PROOF-ZETA-TOY.md` — this note.

## 8. Next steps (for the parent / Sven's tap)

- The 60 on-clock classes in the miniature suggest the concrete next
  search step in general: deepen along probe-meeting branches to depths
  beyond the current cover (here 23–67 vs 13–21). The same probe-residual
  computation can be run on Sven's 106-bridge data once the writeup
  surfaces — it needs only the covered-class list and probe meetings.
- The escape detector (separation certificate, §4) is the open pairing.
- Nothing here is a submission. No Palomar, no upstream PRs, no merges
  without Sven's tap.
