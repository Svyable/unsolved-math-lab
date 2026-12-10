# Bounty Matrix — conjectures.io (pure bounties)

**Date:** 2026-12-09/10 (figures as verified Dec 10). **Sources:** conjectures.io mine
(`LOW-HANGING-FRUIT.md`, with its Dec 10 correction) + independent verification
(`full-mine/VERIFICATION.md`).
**Pool:** $31,584.04 · 277 live bounties · 45 solved / $57,564 paid.
**Takeable today for full closes: $0** (independently corroborated — full-catalog redo,
batch 4: 46 problems, 0 candidates).

Bounties float with TAO and lock at submission — re-verify live before acting.
Only 30 and 517 of our top-10 matrix problems are even in the catalog.

## Gated / watchlist

| Problem | $ | Status | Missing step / note |
|---|---|---|---|
| 936 n!+1 | 1,985 | GATED on abc | `AbcAt (1/2)` — Alpöge V2 trigger |
| 936 n!−1 | 1,985 | GATED on abc | same |
| 936 2^n+1 | 1,985 | GATED on abc | same |
| 936 2^n−1 | 1,996 | GATED on abc | same |
| 936 quartet | **7,951** | GATED on abc | Exact Tier0 match (`Svyable/erdos-tier0-abc` @ `c86cba2`); repo `Svyable/erdos-936` @ `59d470d`; pieces already filed on both 2^n pages |
| 158 | 1,975 | WATCHLIST | B₂[2] analogue of the ESS94 bound; only `lindstrom` is ours; the claimed 39-lemma contrib piece does NOT exist; repo `Svyable/erdos-158` @ `6ff2f52` |
| 60 | 1,162* | WATCHLIST | JenW1N counterexample (verified Nov 13) review pending; if rejected, fc `he_ma_yang` is the beachhead; repo `Svyable/erdos-60` @ `a5601a3` |

\* 60's $1,162 is the locked bounty.

## Open / dead / mismatched

| Problem | $ | Status | Missing step / note |
|---|---|---|---|
| 30 | 2,258 | OPEN | Genuinely open both ways; our `erdos_turan` covers ε ≥ 1/4 only; repo `Svyable/erdos-30` |
| 517 | 2,376 | CLAIMED-ish | Jordan Lean-verified, review pending, proof unpublished |
| 269 | 1,823 | WATCHLIST | JenW1N verified, review pending |
| 406 | 1,991 | DEAD | Sieve proved dead (S(B) = 2^B exactly); needs linear-forms / 3-adic theory |
| 70 | — | UNPAYABLE | Provable, rejected NOT_NOVEL |
| 364 | 2,283 | MISMATCH | Needs nonexistence; Tier0 gives conditional finiteness |
| 364-strong | 2,279 | MISMATCH | Gap bound; Tier0 proves nothing of this form |
| 366 | 2,278 | MISMATCH | Existence question; finiteness neither exhibits nor rules out |
| 770 three | 2,253 | OPEN | Needs gcd(2^n−1,3^n−1)=1 infinitely often |
| 770 parts.i | 2,242 | OPEN | Densities unknown |
| 291 density-zero | 2,237 | OPEN | Strictly harder than parts.i |
| 291 parts.i | 1,996 | OPEN | Shiu conjecture, no adjacency |
| Goldbach | 2,256 | OPEN | Full conjecture, no machinery |
| 930 | n/s | OPEN | First case r=2, may be false; Lean compile INCONCLUSIVE (verify.py passes, build still running) |
| 137 | n/s | MISMATCH | k exponent-one primes vs Tier0 finiteness |
| 153 / 39 / 44 / 340 / 41 | 2,261–2,278 | OPEN | Sidon-adjacent; missing step is the whole open argument |
| 726 | — | CLOSED | Formalization defect already found and paid ($317) |

## Paid / closed

| Problem | $ | Status |
|---|---|---|
| 156 | 5,387 | PAID |
| 12-iii | 4,754 | PAID |
| 1068 | 4,177 | PAID |
| 624 | 3,964 | PAID |
| 13 | 2,299 | PAID |
| Sidon (Erdős 530) | 2,671 | PAID |

## Notes

- **Pieces track:** contrib lemmas earn weight-proportional shares only if the problem later closes — the only near-term money-adjacent path. Needs Sven's call. Our `Rad.lean` lemmas and Tier0 conditionals are piece-shaped for 364 and the 936s (364 already has a published piece on the radical bound).
- **Blockers before ANY submission:** "Test only · submissions disabled" label on 321/324 cards (likely stale); original AI chat logs required; NOT_NOVEL — our public Palomar proofs likely disqualify resubmission; credit price 0.25 vs 0.5 TAO (confirm live); toolchain repackaging (import-free `Main.lean`).
- **Triggers to watch:** Alpöge V2 effective abc discharging `AbcAt(1/2)` → 936 quartet closes; 60 review outcome; pieces-track call.
- **Corrections applied (Dec 10 verification):** 936 quartet $7,951 (not ~$9,000); 158 $1,975 (not $2,287); the "39-lemma contrib piece" for 158 does not exist; 158's missing step is now concrete (B₂[2] analogue of the ESS94 bound); $0 takeable corroborated — no fourth repo earned.
