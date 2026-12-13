# Queue lanes #7–#10 — exact-flip packets (Sven Dec 13 top-10)

Labels: all four **NOT SOLVED**. Each packet pins one exact flip, one control that
kills the naive mechanism, and a tractable falsifier. Finite cores are certified
by `check_lanes.py` (exact rational arithmetic, guards survive `python3 -O`) and
`LanesCore.lean` (core-only, warnings fatal, standard axioms only, zero sorry).
No Palomar / upstream / external action.

## Matrix

| Lane | Target | Naive mechanism killed by | Exact flip (the one lemma) | Falsifier / control status |
|---|---|---|---|---|
| #7 | Erdős 517 Fabry repair | Hall one-slot-per-root matching (erdos-517 PR #79) | Rank of value+derivative (confluent) constraint matrix ≥ repair demand, modulo residue-lane relations | Two even powers: 4 slots, rank 2, opposite values unreachable — **control verified** |
| #8 | Erdős 460 same-endpoint owner reuse | Per-owner / per-band capacity C/b (ec4b6ec power-band bridge) | Aggregate charge after cutoff: Σ over same-endpoint stars of b·Σ_d 1/d bounded at macroscopic scale — or genuine greedy histories with unbounded absolute shortfall | Single star charge tiny (witness 2227136/4290151495 < 1); per-band multiplier already refuted written-only — **aggregate flip open** |
| #9 | Sidon Joint2 (erdos-30 PR #36, merged) | Translation-invariant pooled lag counts | Anchored pair-location statistic J separates every lag-filled non-Sidon control with pooled counts unchanged — else retire J | Control B={0,1,5,8,13,17}: pooled bands equal to Sidon A, J=2≠3 — **statistic survives this control** |
| #10 | Bollobás–Erdős–Tuza maximum hitting | Rounding fractional cover to hit *maximal* independent sets | Rounding lemma on fixed-positive-degree regular graphs hitting every *maximum* independent set with o(n) vertices | K₁,₃: h(maximum)=1 < h(maximal)=2 — maximal target is strictly stronger/wrong. Reduction arXiv:2608.18963 is **CLAIM, not ours; v2 withdrawn** — must be re-derived before use |

## #7 Erdős 517 — Fabry repair rank

PR #79 obstruction: monomials in one residue lane rotate by the same scalar at a
root of unity; two even monomials give two distinct assignment slots but cannot
produce opposite values at ±1. Hall matching counts slots; it does not see rank.

**Replacement:** for exponent set E and roots Λ with value+derivative rows, let
M(E,Λ) be the confluent matrix (rows z^e and e·z^(e−1)). The repair step needs
rank M(E,Λ) ≥ demand after quotienting by exact residue-lane relations — not a
matching. **Exact flip:** prove that rank lower bound for the Fabry repair family
(giving the global Fabry lower bound), or exhibit a lane-collision family where
rank deficiency persists at repair scale (killing the rank route too).
Control (verified): E={2,4}, Λ={±1}: 4 rows, rank exactly 2, value rows identical,
target (1,·,−1,·) unsolvable. Falsifier control: E={1,2} separates value rows —
lane split, not slot count, is the operative variable.

## #8 Erdős 460 — same-endpoint owner reuse

ec4b6ec finite bridge: owner b cannot occur in two non-neighboring power bands
(X_j=2^(K^j), late witness b<d≤b^K), so per-band capacity C/b composes to 2C/b —
*if* local allocation premises hold. Written theorem in the same note: no uniform
per-band multiplier, even past log²n (single quartic band, b·Σ1/d ≥ M/6), but the
star weight is tiny, so no absolute shortfall is forced. No density-one or
per-owner substitute is accepted.

**Exact flip (either horn):** (i) aggregate charge after cutoff — bound
Σ_{same-endpoint stars} b·Σ_d 1/d at macroscopic scale uniformly in the endpoint;
or (ii) genuine greedy histories (not CRT-isolated stars) whose same-endpoint
reuse forces unbounded absolute shortfall, breaking the exact charge. The naive
many-star CRT cannot do (ii): Z stars at d≈KP with Z log P ≤ log n force
Z/P ≪ √(K/P)/log P. Verified finite anchor: n=137566, b=17, d∈{64715,66293},
owner prime 263, translates 263·277 and 263·271, single-star charge < 1.

## #9 Sidon Joint2 — anchored statistic vs lag-filled control

PR #36 (merged) pinned J(A,S,W)=Σ_{s∈S} C(|A∩[s,s+W]|,2), lag-blindness via the
homometric pair, and the open residual: naive budget |S|·W is loose
(J/(|S|W)=0.017–0.152 at standard scales); sharper multiplicity-weighted budget +
anchor/width search remain open. No coefficient claimed.

**Exact flip:** J (or its multiplicity-weighted refinement) must reject *every*
lag-filled non-Sidon control whose pooled lag counts are unchanged; a single
control with pooled counts unchanged and J at/above the Sidon threshold retires
the statistic. Control run here: A={0,1,4,10,12,17} Sidon, B={0,1,5,8,13,17}
non-Sidon (repeated lag), pooled band counts identical ({0:6,1:6,2:3} at width 6),
J(A)=3 ≠ J(B)=2 at anchors {0,13}, W=4 — J survives this control; the flip is the
uniform statement over the full control family at endpoint-budget threshold scale,
not this instance.

## #10 Bollobás–Erdős–Tuza — maximum, not maximal

Conjecture: α(G)≥cn ⇒ h(G)=o(n), h = min hitting set for *maximum* independent
sets. arXiv:2608.18963 (Bai–Chang–Yan) claims equivalence to regular graphs of any
fixed positive linear degree — **v2 withdrawn (Sep 8, 2026); CLAIM, not ours.**
The reduction must be re-derived and certified before it can carry weight; the
packet does not use it as a premise.

**Exact flip:** a rounding lemma on d-regular graphs (d≥ρn, ρ>0 fixed, α≥cn)
converting the fractional hitting cover into an integral o(n) set hitting every
*maximum* independent set — or a regular family with fractional optimum o(n) but
integrality gap Ω(n) for maximum-hitting (killing rounding, not the conjecture).
Control (verified): K₁,₃ has h(maximum)=1 but h(maximal)=2; any rounding proof
that secretly hits maximal sets proves a stronger, false-in-general target and
must be rejected at audit. Boundary: Alon-type logarithmic bounds already cover
dense regular α>(1/4+ε)n; the flip lives at small fixed c.

## Certification

- `python3 check_lanes.py` and `python3 -O check_lanes.py`: ALL LANES PASS.
- `lean -DwarningAsError=true LanesCore.lean` (rc2 toolchain): exit 0, axioms
  printed per theorem (standard only), zero sorry.
- Residuals are exactly the four flips above; nothing here is a solve, a
  coefficient, or submission-ready.
