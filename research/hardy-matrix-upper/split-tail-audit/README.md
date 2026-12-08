# Split-tail middle-strip audit

A skeptical audit of the middle-strip step in [ALL-DIMENSIONS.md](../ALL-DIMENSIONS.md) at commit 50767eb.

- **Ledger:** [AUDIT.md](AUDIT.md). It records the frozen statement, the forward and reverse audit, break attempts and the verdict.
- **Independent replay:** [independent/](independent/), a Python + Arb checker written from the prose.
- **Lean:** [lean/](lean/), kernel-checked elementary lemmas and box coverage, using only standard axioms.

Verdict: no gap found in the frozen step. The proof is still computer-assisted and not end-to-end Lean-checked. See AUDIT.md for which steps are written-only.
