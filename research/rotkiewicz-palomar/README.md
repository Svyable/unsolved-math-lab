# Rotkiewicz's theorem (1965) — Palomar package

Lean 4 formalization of Rotkiewicz's theorem in the exact Formal
Conjectures form
(`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`,
`FormalConjectures/Wikipedia/Mersenne.lean`, category `research solved`,
upstream proof a `sorry`):

> If infinitely many Mersenne numbers `2^n - 1` are squarefree, then
> infinitely many primes are not Wieferich primes.

The implication is proved unconditionally as stated. Classical
mathematics (Rotkiewicz, *Mat. Vesnik* **2** (17) (1965), 78–80); the new
part is the Lean proof. This package does **not** prove infinitely many
squarefree Mersenne numbers exist, nor infinitely many non-Wieferich
primes unconditionally.

Proof: if only finitely many primes are non-Wieferich, every prime factor
of a squarefree `2^n - 1` is among them (a Wieferich prime `p ∣ 2^n - 1`
satisfies `p^2 ∣ 2^n - 1` by lifting the exponent), so `2^n - 1` divides
their fixed product and `n` is bounded.

- `Challenge.lean` — exact statement and definitions (Wieferich
  definitions copied verbatim from Formal Conjectures, Apache-2.0;
  `mersenne` is Mathlib's).
- `Solution.lean` — proof, zero `sorry`/`native_decide`, standard axioms
  only (`propext`, `Classical.choice`, `Quot.sound`).
- Toolchain: Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.
- `comparator.json`, `formalization.yaml` — Palomar metadata.

## Schinzel / Erdős 977 scoping note (not part of this entry)

Next exact statement in reach: `erdos_977.variants.schinzel` in Formal
Conjectures — `∀ n, 12 < n → 2 * n < Nat.maxPrimeFac (2 ^ n - 1)`
(Schinzel, *On primitive prime factors of a^n − b^n*, Proc. Cambridge
Philos. Soc. 1962, 555–562; also `research solved`, upstream `sorry`).
Stall risk: the even-`n` case in Schinzel's argument shows `2^n - 1` has
at least two primitive prime divisors (ab a square or twice a square,
excluding `n = 4, 6, 12` for `a = 2, b = 1`); formalizing that step needs
the 1962 paper's argument, not just Zsigmondy/Bang–Carmichael (which gives
only `P(2^n - 1) ≥ n + 1`). Scoping only; no proof started.
