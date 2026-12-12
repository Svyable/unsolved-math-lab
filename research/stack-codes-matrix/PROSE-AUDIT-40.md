# Prose-candidate audit (remaining 40) — exact / prose / none

Date: 11 Dec 2026. Protocol as PROSE-AUDIT-7.md: Tao definition from
`teorth/optimizationproblems` `constants/<id>.md` (fetched live 11 Dec 2026)
vs the candidate's registered statement (Palomar entry abstract via registry
API, total 2,568 at fetch; `Challenge.lean` read directly where the abstract
was insufficient — C39a, C11b, C37a) or fc statement (C1a, C27a/508,
C28a/505, C3b/c/d via 806/1097). Direction-of-inclusion checked in every
case. Labels: `EXACT-VALUE` / `EXACT-BOUND` / `EXACT-IMPLICATION (weak)` as
in PROSE-AUDIT-7 (map to classification `exact`); `KILLED` = adjacent
statement, no implication for Tao's constant as identified (maps to `none`,
C10c precedent); `PROSE-UNRESOLVED` = candidate plausibly on-target but ID
not recorded in the matrix, or extraction lemma not in the entry (stays
`prose` — not killed on absent evidence). No new theorem about any constant
is claimed; nothing submitted anywhere.

Net classification move (116 unmatched): exact 8 → 19, prose 40 → 7,
none 68 → 90. The join gap is now mostly absence (90/116), not audit debt:
only 7 prose candidates remain, 6 of them blocked on a missing candidate ID
in the matrix row, 1 (C20b) on an extraction lemma.

## Exact (11)

| Constant | Candidate | Verdict | Implication for Tao constant |
|---|---|---|---|
| C90a | PALOMAR-2026-10-05-000002 | EXACT-IMPLICATION (weak) | `minimum_modulus_bound`: ∃ absolute B, min modulus ≤ B, so C90 ≤ B finite; B unspecified in entry, far from Tao's ≤615999 / <14000 rows |
| C53a | PALOMAR-2026-11-22-000017 | EXACT-IMPLICATION | D(C_{mp^a}⊕C_{mp^b}⊕C_{mp^c}) = m(p^a+p^b+p^c)−2 (m=2,3,4) gives D(C_n^3)=3n−2 on that family, ratio exactly 3, so C53 ≥ 3; no sup upper bound |
| C9a | PALOMAR-2026-12-04-000055 | EXACT-BOUND | Lovász θ bound Θ(C7) ≤ 7cos(π/7)/(1+cos(π/7)), fc-verbatim statement |
| C27a | fc Erdős 508 | EXACT-BOUND (statement layer) | `HadwigerNelsonAtLeastSix` (formal_proof link in fc) + `AtMostSeven`: 6 ≤ χ(ℝ²) ≤ 7; no Palomar entry, proof not re-audited here |
| C28a | fc Erdős 505 | EXACT-IMPLICATION (weak) | `erdos_505` (Borsuk fails somewhere) + `small_dim` (holds n≤3): 4 ≤ C28 < ∞; smallest failing dimension not pinned |
| C37a | PALOMAR-2026-11-26-000003 | EXACT-IMPLICATION | Challenge witness deg=3, s=6 gives C37 = sup log s/log deg ≥ log6/log3; entry's asymptotic `degSensitivityExponent` is a distinct constant (entry itself flags this) |
| C11b | PALOMAR-2026-11-23-000002 | EXACT-BOUND | Challenge `thm_1_1`: E√(h_A) ≥ |A|√(log₂|A|⁻¹); half-size gives E√h_A ≥ 1/2, so β=1/2 admissible, C11b ≤ 1/2; matching lower bound (β<1/2 fails) not in entry, value not claimed |
| C34a | PALOMAR-2026-10-19-000011 | EXACT-BOUND | Gauge r·exp(−(log 1/r)^θ), 2/3<θ<1: dim_H E > 1 ⇒ H^gauge(E)=∞ (gauge ≫ r^s, 1<s<dim) ⇒ \|Δ(E)\|>0, so C34 ≤ 1 |
| C54a | PALOMAR-2026-11-25-000005 | EXACT-VALUE | ‖B‖_p = p*−1 for all 1<p<∞ (Iwaniec), so sup ratio C54 = 1 |
| C63a | PALOMAR-2026-12-05-000072 | EXACT-BOUND (weak) | Δ(x)=O(x^{1/2}) and Δ≠o(x^{1/4}): 1/4 ≤ C63 ≤ 1/2 (Tao best upper 131/416 not in entry) |
| C64a | PALOMAR-2026-12-05-000072 | EXACT-BOUND (weak) | \|E(r)\| ≤ 2√2πr and E≠o(r^{1/2}(log r)^{1/4}): 1/2 ≤ C64 ≤ 1 (Tao best upper 131/208 not in entry) |

## Killed → none (22)

| Constant | Candidate | Why no implication |
|---|---|---|
| C1c | fc 1a only | max autoconvolution (nonnegative) ≠ min autocorrelation over t∈[0,1] |
| C1d | fc 1a only | nonnegative max ≠ signed max_t\|f*f\|; Tao page itself warns these are conflated |
| C29a | 2026-12-03-000096, 2026-09-30-000012 | kissing dims 11/13 and 3 only; nothing about τ₅ |
| C13b | 2026-12-05-000039 | Rado unit-ball covering density f(B^d) ≠ Lebesgue universal-cover area for diameter-1 sets |
| C3b, C3c, C3d | fc 806/1097 | integer sum-difference / common differences in APs ≠ real SD-graph exponents / σ≤δ^θ |
| C23c | 2026-12-08-000065 | Hadamard count upper rate exp(O(n²/log n)) ≠ uniform asymptotic N_{n,4t}∼A_{n,4t} regime exponent α |
| C39a | 2026-12-08-000048 | Challenge read: fractional illumination ≤2^d (d=3: ≤8) is the wrong direction for integer H₃ (fractional ≤ integer); H(d) rate is large-d only |
| C35a | 2026-10-12-000006 | constant-step GD sharp bounds; Tao C35 is over time-varying schedules (restricted class) |
| C83a | fc Wirsing mentions | no statement of λ₂ / C83 anywhere in candidate |
| C89a/b/d | Ramsey multiplicity K6/trees | different graph's multiplicity constant; no implication for K4/K5/K7 as identified |
| C96a | 2026-12-08-000061 | weighted fractional triangle covering/packing ratio 7/4 ≠ oriented min-out-degree threshold (conjectured 1/3) |
| C15b | matmul rank entries | rank bounds, no ω(k)=2 statement; α not addressed |
| C43a | Steiner horseshoe | construction ≠ Steiner ratio infimum |
| C10a | 2026-08-26-000002 | Grothendieck–Bessel Gram constant K=1 ≠ real Grothendieck constant K_G^ℝ |
| C21b | Epstein zeta entry | adjacent zeta ≠ disc −15 principal Epstein de Bruijn–Newman constant |
| C40a | Smyth/Mahler entries | Smyth-type bounds ≠ Lehmer infimum over all integer polynomials |
| C46a | 2026-11-19-000026 | local endpoint restriction, L² input, p=4 at n=2, log R factor ≠ global L^∞(S²)→L^p exponent |
| C62b | 2026-12-11-000007 | GRH-conditional, t-aspect Lindelöf ≠ unconditional q-aspect central-value exponent μ_Dir |

## Prose-unresolved (7) — exact blockers

| Constant | Candidate as recorded | Blocker |
|---|---|---|
| C23a | Palomar Hadamard exclusion entries | candidate ID not recorded; exclusion of what orders/constructions unverified |
| C100a | Palomar planar triangle entries | ID not recorded |
| C44a | Palomar Boolean-function entries | ID not recorded; relevant-variables statement unverified |
| C55a | Palomar chromatic-index entries | ID not recorded; acyclic vs ordinary index unverified |
| C69a | Palomar Sendov entries | ID not recorded (fc 504 is minimax angle, not Sendov — already flagged) |
| C62a | Palomar Lindelöf-from-RH entries | conditional class is exact-implication shaped (RH ⇒ C62a=0) but ID/statement not recorded; conditional label must not be read as unconditional bound |
| C20b | PALOMAR-2026-11-01-000014 KLS Poincaré | dimension-free Poincaré bound stated; extraction Poincaré ⇒ sup L_μ finite (isotropic constant) is not in the entry — that equivalence lemma is the flip |

Residual queue: record candidate IDs for the 6 ID-missing rows (registry
title search, then same protocol); C20b extraction lemma; competitive
bounds for the weak exacts (C63a/C64a Huxley exponents, C90a explicit B,
C53a sup upper bound) are formalization targets, not audit debt.
