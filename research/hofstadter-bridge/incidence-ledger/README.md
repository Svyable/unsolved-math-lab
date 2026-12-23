# Reflect: the incidence ledger across Erdős 460 / 650 / 539

Sven, Dec. 23, 2026: "Reflect and attack." Hofstadter loop:
Pyramid → Bridge → Clone → **Reflect** → Reconstruct. This packet is the
Reflect step over three live lanes, plus the smallest attack it licenses:
certify the shared accounting skeleton in Lean so each lane's remaining
obligation is stated as an exact hypothesis, not a vibe.

**Exact label: THEOREM (Lean, core-only) — certified classical
bookkeeping interface; clone-plan only.** Double counting is not novel,
this is not a bridge proved, and no proof status moves between lanes.
The clone inherits the proof plan, never the proof status. Shared
premise is accounting; shared explanation requires the exact bridge
lemma — a cap proof transported from one lane into another — which is
**not** claimed here.

## The shape (geometry first)

A bipartite incidence: sites (bins) on one side, tokens on the other,
weighted edges carrying charge. One ledger, three readings:

```text
        tokens (caps live here)
          ○   ○   ○   ○
         ╱│╲ ╱ ╲ │  ╱
        ╱ │ ╲   ╲│ ╱        charge flows along edges;
       □  □  □  □  □        balance: Σ bins = Σ tokens
        sites (loads live here)
```

1. **Averaging → cheap site.** Total ≤ k·n ⇒ some site load ≤ k.
2. **Overflow → hot site / elimination.** Total > k·n ⇒ some site
   breaks cap k; contrapositively a per-site cap bounds the total.
3. **Token cap → forced expansion.** Every token ≤ c and total hot
   ⇒ a·n < c·m: the token side must be large (many distinct tokens).

## Clone matrix (plan crosses, status does not)

| Lane | Sites | Tokens / charge | Ledger reading | Hypothesis already discharged there | Owed (exact wall) | Falsifier that kills the clone |
|---|---|---|---|---|---|---|
| **460** proper-only sum | integers n in a dyadic shell (m, 2m] | selected marks a; charge = proper reciprocal contribution | averaging: shell total ≤ 84m ⇒ cheap n ≤ 84 | mean-42 total bound; (ii) FC negation closed, Palomar accepted Dec. 23 | (i) full and (iii) rough divergence: a pointwise cap/total estimate at every scale | Lemma L: single-rail raw cap M ≤ C(1+W) already falsified; label price 1/p vs owner 1/b ratio unbounded — naive cap clone is dead, weighted charging invariant owed |
| **650** open-3N | marks a ∈ A; one-type slots {A,B,C,D} | threaded steps (d, e types); per-mark cap 2 (written only) | overflow/elimination: cap + pair ledger ⇒ shapes (8,5)/(8,6)/(7,6) impossible — aggregate overflow is sufficient, not necessary; exactness needs a Hall-subset-indexed ledger | middle-third/equal-step tokens (#171); per-mark arithmetic core Lean (#175); m*=17 assembled Dec. 20 + archival replay PASS (source-only replay is the separate wall) | reduction claims 1–3 (slot classification/uniqueness, one-type 2g ≥ N), right-edge mirror, #174 pair ledger in Lean — threaded-steps route not Lean-closed | a mark with 3 one-type threaded steps, or slot classification failing at some phase — either kills \|T\| ≤ 6 route |
| **539** cofactor set Q(A) | a ∈ A (or pairs (a, b)) | cofactors q = a/gcd(a,b); **no per-token cap** — q=1 absorbs ~n²/2 pairs in the 2^k chain | pair-encoding injectivity a ↦ (a/gcd, b/gcd) into Q×Q gives n ≤ \|Q\|²; expansion beyond √n is exponent-vector entropy/fan weighting, not a token cap. Upper C=9 (#440) is a construction, the opposite direction — not a ledger reading | Θ-order: lower √n·exp(√log n / 64) large n (#432), upper √n·exp(9√log n) (#440) | exact exponent constant in [1/64, 9] | naive cap clone already dead (unbounded multiplicity); surviving entropy form dies only to a construction with exponent constant < 1/64 |

## Reflect: what the three wins actually shared

Not the ledger — that's accounting. The wins shared **definition-first
token choice**: proper-only marks (460), middle-third hit profile +
equal-step run (650), cofactor q = a/gcd(a,b) (539). In each lane the
right token made a cap/total estimate provable; the ledger then read
the estimate in the direction the lane needed. Reflection therefore
re-ranks the frontier: spend on token definitions and cap proofs, not
on more accounting.

## Promotion test (interface → mechanism)

Pre-registered, so Reflect cannot grade its own homework. The ledger
promotes from bookkeeping interface to reusable mechanism component
only if: (1) the same theorem is used verbatim in ≥2 lanes with no
domain averaging patch doing the work; (2) L, w, caps, and totals are
proved from domain math, not assumed in conclusion-equivalent form;
(3) the cheap/hot site back-translates to a domain object or bound;
(4) at least one instantiation closes a previously open case or
removes an exceptional case; (5) holdout: develop on two lanes, test
unchanged on the third. Ablation check: if deleting the ledger costs
two lines of ordinary averaging, it stays bookkeeping.

Cap column audit (Dec. 23): unused/falsified in 460, written-only in
650, false as stated in 539 — until that column is uniform, Reflect
has extracted a vocabulary and proof-plan template, applied to the
extraction itself. The ledger is genuinely finite only in 650; in 460
it is a truncation feeding an asymptotic conclusion, in 539 uniformity
in n is the entire content.

**Next flip (attack):** discharge 650 claims 1–3 + mirror in Lean and
close |T| ≤ 6 for (8,5)/(8,6)/(7,6) through the overflow reading —
first exact-reuse test of the promotion criteria. Palomar/upstream
remain Sven's clicks; nothing here is submission-ready for any lane.

## Verification

Core Lean v4.36.0, no Mathlib imports:

```bash
./check.sh
```

Exit 0, `-DwarningAsError=true`, zero sorry/admit/native_decide;
`#print axioms` for all seven exported declarations:
`[propext, Quot.sound]` (subset of standard three). Checker
`check_ledger.py`: 101,920 checks — exhaustive small incidence lists +
random lists against an independent oracle, falsifiers (out-of-range
coordinate breaks balance, cap c+1, uniform-k breaks <k), boundaries
(equality cases, overflow sharp at k+1, private-ink tight), mutants
(phantom bin ≤ n, duplicate elimination, ≥ overflow) rejected;
explicit `check()`, passes plain and `python3 -O`.
