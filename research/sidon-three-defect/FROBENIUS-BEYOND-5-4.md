# Frobenius deficit beyond q^(5/4): the bootstrap

**Status:** written proof + exact replay of the finite parameter arithmetic
(`frobenius-beyond-5-4.mjs`, exit 0; log `frobenius-beyond-5-4.log`).
No Lean certification. No Erdős #30 bound asserted. No Palomar.
Same standard as PR #38: the asymptotic statements are written proofs;
the replay checks the finite arithmetic they rest on.

**Task:** Sven item #8 — extend the Frobenius deficit beyond its scale
q^(5/4), or bottle exactly why none exists.

## 0. Verdict — (a): the Frobenius route DOES extend beyond q^(5/4)

**The different ingredient is the bootstrap:** use the theorem's own
o(√q) bound at scale ~q as the *overlap* bound, in place of the crude
Sidon overlap bound √(2s/t). The Sidon bound is what forced the
multiplier t ≫ s/q; the bootstrap bound only needs s/t ≤ q·w₁(q) with
w₁ → ∞, i.e. t ≥ s/(q·w₁) — weaker by a super-polylogarithmic factor,
and that factor is exactly what reopens the multiplier window at and
beyond α = 5/4.

**What it proves, at what scale, under which hypotheses.**
Fix a prime p, let q = p^e → ∞, and let D be the classical trace-zero
Singer perfect difference set mod v = q²+q+1 (or any translate or unit
multiple). Let M_q(s) be the largest number of marks of D in a cyclic
arc of span ≤ s. Then:

- **(First step, full strength.)** M_q(s) ≤ (1/√2 + o(1))√q for
  s ≤ q^(5/4)·(log q)^(1/4). In particular the 1/√2 deficit holds at
  s = q^(5/4) *exactly*, where the old mechanism's multiplier interval
  is empty.
- **(Iteration, degrading constant.)** For every fixed α < 3/2 there is
  a constant c(α) < 1 with M_q(s) ≤ (c(α) + o(1))√q for s ≤ q^α.
  The constants are explicit: α₀ = 5/4, c₀ = 1/√2;
  α_{k+1} < 3/4 + α_k/2, c_{k+1} = (c_k + √(2 − c_k²))/2; see §5.
- **(Terminal wall.)** No constant < 1 is possible at any s ≥ q^(3/2):
  the averaging lower bound M_q(s) ≥ s(q+1)/v gives
  M_q(q^(3/2))/√q ≥ 1 − 1/v → 1. So the Frobenius deficit range is
  *exactly* α < 3/2. The route is closed at 3/2, not at 5/4.

**What did not change.** The 5/4 obstruction for the *original*
mechanism is real and stays pinned (§2): with the Sidon overlap bound
the multiplier interval is literally empty at α = 5/4. The bootstrap
does not find a multiplier in that empty interval — it changes the
overlap input so the interval is no longer the binding constraint.

## 1. Spec and premises (sources)

Setting: p fixed, q = p^e → ∞, v = q²+q+1, D the trace-zero Singer
set, |D| = q+1. Frobenius multipliers t = p^k preserve D (affine
symmetry f_t(x) = a + t(x−a)); see `FROBENIUS-CLUSTER-DEFICIT.md`,
commit `e4b47f8` (PR #38). Logs are natural logs.

Premises (all used as stated; nothing new assumed):

- **(P1) Single-cluster bound.** (2) of `SINGER-CIRCULAR-EDIT-BUDGET.md`
  §1, commit `c558634` (PR #34): for an arc of span s with m marks,
  (H−s+1)·max(0, m−μ)² ≤ qH(1−H/v), μ = (q+1)H/v. Taking s ≪ H ≪ q^(3/2)
  gives m ≤ (1+o(1))√q for every s = o(q^(3/2)). This is the input the
  Frobenius note calls "the existing single-cluster bound"; it is
  legitimate at s = o(q^(5/4)) and beyond, because the window H is
  chosen ≫ s, not H ~ s. (Checked firsthand: the centered variance is
  what makes it work — the uncentered count ΣX² = H²+qH would only give
  m² ≲ 2q+4s.)
- **(P2) Inverse-strip overlap bound.** If C ⊂ D lies in an arc of span
  s and u is a multiplier with (u+1)s < v, then
  |C ∩ f_u(C)| sits in a single inverse strip of length s/u, so its size
  z satisfies z(z−1)/2 ≤ s/u (Sidon differences). Finite identity,
  replayed at `e4b47f8`: 380,313 checks, re-run firsthand in this task
  (see §7).
- **(P3) Disjoint centered packing (budget).** For disjoint F_i ⊂ D in
  arcs of spans t^i·s and any H > t^{J−1}s,
  Σ_i |F_i|²(H−t^i·s) ≤ qH(1−H/v) + [2n(q+1)−n²]H²/v, n = |∪F_i|.
  Finite identity, replayed at `e4b47f8`: 191,817 checks, re-run
  firsthand in this task (see §7).
- **(P4) Bullet 1 (o(√q) at scale q).** `FROBENIUS-CLUSTER-DEFICIT.md`,
  `e4b47f8`: for s ≤ Cq (C fixed), M_q(s) = O(√(q log log q / log q)) =
  o(√q), proved with t₀ ∈ [(log q)^4, p(log q)^4],
  J₀ = ⌊(log q)/(16 log log q)⌋, H₀ = ⌊q^(11/8)⌋.
- **(P5) Bullet 2 (1/√2 below q^(5/4)).** Same source: for fixed J ≥ 2
  and s ≤ Cq^(1+α) with Jα < 1/2, M_q(s) ≤ (1/√J+o(1))√q; in
  particular the 1/√2 factor for s = o(q^(5/4)), J = 2.
- **(P6) Obstruction table.** `cyclic-defect-results.md`, commit
  `2edf8b6`: the (s,t,H) two-scale squeeze with the Sidon overlap bound
  is feasible exactly below α < 1+1/(2J) and empty at/above; at α = 5/4,
  J = 2, no multiplier exists at any q ≤ 2²². Fixed-characteristic scan
  (same commit): M_q(s)/√q flat ~1.0–1.8 at s ≤ q^(5/4) in each fixed
  characteristic, no trend; climb to 2.00–2.20 at s = q^(3/2).

## 2. The exact obstruction of the original mechanism (bottled, as contrast)

The original J = 2 argument needs a multiplier t satisfying two
inequalities simultaneously:

- (i) **Overlap:** the disjointification loss per image is
  1 + √(2s/t) (by (P2)); for it to be o(√q) one needs t ≫ s/q.
- (ii) **Window:** the largest image arc has span ts, and the budget
  (P3) needs a window H with ts ≪ H ≪ q^(3/2) (the upper bound is the
  correction term [2n(q+1)−n²]H²/v being o(qH), with n = O(√q) by (P1));
  so one needs t ≪ q^(3/2)/s.

At s = q^α these read t ≫ q^(α−1) and t ≪ q^(3/2−α). At α = 5/4 both
bounds are q^(1/4): writing t = c·q^(1/4), the argument needs c → ∞
(for (i)) and c → 0 (for (ii)) at once. That is the exact failure
point — a single parameter forced both ways, not a vague difficulty.
For α < 5/4 the interval (q^(α−1), q^(3/2−α)) is non-empty and
contains a power of p for large q; for α > 5/4 it is empty as a real
interval, so *no* multiplier set (not just the p-powers) can save the
argument with the Sidon overlap input. This is what the obstruction
table (P6) pins. The correction term in (ii) is essentially sharp (the
marks of D∖F near F really do contribute ~nH²/q), so widening H does
not help either: allowing H ~ q^(3/2) only costs a constant factor and
does not move the exponent boundary.

## 3. The different ingredient: the bootstrap overlap bound

The overlap z = |C ∩ f_t(C)| sits in an arc of span s/t (P2), so
z ≤ M_q(s/t) — the *theorem itself*, applied at the smaller scale s/t,
bounds the overlap. The Sidon bound z ≤ √(2s/t) is only the crudest
such bound; it is nearly sharp as a bound on M_q (the fixed-char scan
has M_q(q)/√q ~ 1.0–1.4 against the Sidon cap √2), so no slack can be
squeezed from it — the improvement must come from replacing it.

**Lemma A (bullet-1 range extension).** With the *original* bullet-1
parameters (P4) — t₀ ∈ [(log q)^4, p(log q)^4],
J₀ = ⌊(log q)/(16 log log q)⌋, H₀ = ⌊q^(11/8)⌋ — one gets
M_q(s) = O(√(q/J₀)) = o(√q) for s ≤ q·w₁(q), where
w₁(q) = (log q)(log log q)².

*Proof.* Substitute s = q·w₁ into the bullet-1 proof (P4) and check the
five constraints: (a) loss J₀·√(2qw₁)/(log q)² = o(√(q/J₀)) ⟺
J₀^{3/2}√w₁ ≪ (log q)², which holds since
J₀^{3/2}√w₁/(log q)² ~ 1/(64√(log log q)) → 0; (b) window
t₀^{J₀−1}·qw₁ = q^{5/4+o(1)}w₁ ≪ H₀ = q^{11/8} since w₁ ≪ q^{1/8};
(c) correction J₀H₀ = J₀q^{11/8} ≪ q^{3/2}; (d) strip
(t₀^{J₀−1}+1)·qw₁ ≪ v ~ q²; (e) s/q = w₁ ≪ t₀ ~ (log q)^4. The
single-cluster input n₀ = O(J₀√q) uses (P1) at s = qw₁ = o(q^{3/2}).
∎

The replay (§7, part 1) verifies all five constraints along a ladder
q = p^e, p ∈ {2,3,5}, e ≤ 1500: first rung with J₀ ≥ 2 and all five
passing is e = 256 (p = 2), e = 192 (p = 3), e = 128 (p = 5); the loss
ratio is ~0.005 throughout. Note J₀ grows only like
(log q)/(16 log log q) — the asymptotic regime is far away (see §7).

*Remark (optimization, not needed below).* Optimizing (a,b) in the
bullet-1 parameters pushes w₁ to exp((1/2−o(1))√(log q·log log q)):
balance the loss cap w₁ ≪ (log q)^{a−3}(log log q)³ against the
window cap w₁ ≪ q^{1/2−a/b}/J₀ at a² ≈ (log q)/(4 log log q).
The clean w₁ above suffices for everything claimed here.

The point of Lemma A: the overlap bound now only needs s/t ≤ q·w₁,
i.e. **t ≥ s/(q·w₁)** — weaker than the Sidon requirement t ≫ s/q
by the factor w₁ → ∞. At s = q^(5/4) the lower bound drops from
≫ q^(1/4) to ≥ q^(1/4)/w₁, while the window upper bound stays
t ≪ q^(1/4). The window [q^(1/4)/w₁, o(q^(1/4))] is non-empty, and
its multiplicative width w₁/ω → ∞, so it contains a power of p.

## 4. First step: the full 1/√2 deficit to s ≤ q^(5/4)·(log q)^(1/4)

**Theorem B.** In the setting of §0,
M_q(s) ≤ (1/√2 + o(1))√q for s ≤ q^(5/4)·(log q)^(1/4).

*Proof.* Let S = (log q)^{1/4}, ω' = (log q)^{1/4}, and s ≤ q^{5/4}S.
Choose a power of p, t, in [q^{1/4}S/w₁, q^{1/4}/(Sω')] (Lemma A
w₁ = (log q)(log log q)²). The interval's multiplicative width is
w₁/(S²ω') = (log q)^{1/4}(log log q)² → ∞, so such a t exists for
large q. Overlap: s/t ≤ q·w₁, so by Lemma A, z = |C ∩ f_t(C)| ≤
M_q(s/t) = o(√q). Disjointify: |F₀| = m, |F₁| ≥ m − o(√q), n ≤ 2m =
O(√q) by (P1). Window: ts ≤ q^{3/2}/ω'; take H = q^{3/2}/(log q)^{1/8},
so ts ≪ H ≪ q^{3/2} and s/H → 0. Budget (P3), divided by H:
m²(1−o(1)) + (m−o(√q))²(1−o(1)) ≤ q(1+o(1)), the correction being
≲ 4H/q^{3/2} = 4/(log q)^{1/8} → 0. Hence 2m² ≤ (1+o(1))q. ∎

The replay (§7, part 2) exhibits the multiplier: at p = 2 the interval
first contains a power ≥ p at e = 10 (t = 2); at p = 3, 5 at e = 8
(t = 3, 5). The width grows (p = 2, e = 1500: 8.10 log₂ units,
t = 2^362), and both derived conditions (overlap scale, window) are
verified with explicit positive margins at every rung. The only rung
with no admissible t is p = 2, e = 8, where the interval contains only
t = 1 (the identity — not a multiplier for this argument).

## 5. Iteration: a strict deficit for every α < 3/2

**Step lemma.** Suppose M_q(L) ≤ (c_k + o(1))√q for all L ≤ q^{α_k}
(with c_k < 1). Then for every α_{k+1} < 3/4 + α_k/2,
M_q(s) ≤ (c_{k+1} + o(1))√q for s ≤ q^{α_{k+1}}, where
c_{k+1} = (c_k + √(2 − c_k²))/2.

*Proof.* At s = q^{α_{k+1}}, choose a power of p, t, with
q^{α_{k+1}−α_k} ≤ t ≪ q^{3/2−α_{k+1}} (possible: the interval has
multiplicative width q^{3/2+α_k−2α_{k+1}}/ω → ∞, a positive power of
q). Then s/t ≤ q^{α_k}, so the overlap z ≤ (c_k+o(1))√q by hypothesis.
Budget (P3) with H between ts and q^{3/2} (e.g. H = q^{3/2}/log q;
correction ≲ 4/log q → 0; s/H → 0 since α_{k+1} < 3/2) gives, for
m = c√q > c_k√q, c² + (c−c_k)² ≤ 1, i.e. c ≤ (c_k+√(2−c_k²))/2. ∎

Starting from Theorem B's (α₀, c₀) = (5/4, 1/√2) and iterating,
α_k = 3/2 − 2^{−2−k} → 3/2 and c_k → 1. The replay (§7, part 3)
verifies the recursion and the budget quadratic at each step:

| k | α_k | c_k | 1 − c_k |
|---|---|---|---|
| 0 | 1.250000 | 0.707106781187 | 2.929e−1 |
| 1 | 1.375000 | 0.965925826289 | 3.407e−2 |
| 2 | 1.437500 | 0.999438299322 | 5.617e−4 |
| 3 | 1.468750 | 0.999999842335 | 1.577e−7 |
| 4 | 1.484375 | 1 − 1.243e−14 | 1.243e−14 |
| 5 | 1.492188 | 1 − 7.724e−29 | 7.724e−29 |
| 6 | 1.496094 | 1 − 2.983e−57 | 2.983e−57 |
| 7 | 1.498047 | 1 − 4.450e−114 | 4.450e−114 |

The deficit degrades doubly-exponentially fast: 1 − c_{k+1} ~ (1−c_k)²/2.
So the iteration proves *a* strict deficit (c(α) < 1) for every fixed
α < 3/2, but the explicit constants are practically useless past
α ≈ 11/8 (c ≈ 0.966) and absurd past α ≈ 23/16 (c ≈ 0.9994). The
sharp, usable extension is Theorem B; the iteration's value is the
qualitative fact that the deficit never vanishes before 3/2.

**Why J = 2 is optimal here.** Larger J shrinks the range in the
Sidon version (α < 1+1/(2J), (P6)) and does not help the bootstrap:
the window forces t^{J−1}s ≪ q^{3/2}, hence t small, hence s/t large,
hence a worse overlap bound — and the sequential disjointification
losses add, so a third image, having already lost the overlaps with
both previous images (~c_k√q each), contributes ~0. A many-image
argument would need the pairwise intersections to *coincide* rather
than add; whether C ∩ f_p^i(C) and C ∩ f_p^j(C) overlap each other
enough for that is open (speculation, not claimed).

## 6. Terminal wall at 3/2 (averaging)

**Theorem D.** M_q(s) ≥ s(q+1)/v (max ≥ average: each mark lies in s
windows of length s). At s = q^(3/2) this is
M_q(q^(3/2))/√q ≥ (q+1)q/(q²+q+1) = 1 − 1/v → 1, verified as an exact
rational in the replay (§7, part 4): q = 4 gives 20/21 = 0.952381,
q = 16 gives 0.996337, q = 2^24 gives 1 − 3.55e−15. For α > 3/2 the
lower bound is q^{α−3/2} → ∞, so M_q(s) ≫ √q there. Hence no
constant < 1 is possible at any s ≥ q^(3/2): the Frobenius deficit
range is exactly α < 3/2. This also matches the scan (P6): the observed
ratios at s = q^(3/2) are 2.00–2.20, above the lower bound ~1, with no
contradiction.

## 7. What the replay checks, and what it does not

Run: `node research/sidon-three-defect/frobenius-beyond-5-4.mjs`
(exit 0; full output in `frobenius-beyond-5-4.log`).

- **Part 1** verifies the five Lemma A constraints along q = p^e
  (p = 2, 3, 5; e ≤ 1500), with the actual least power t₀ ≥ (log q)^4
  and J₀ = ⌊(log q)/(16 log log q)⌋. First rung with J₀ ≥ 2 and all
  five passing: e = 256 (p = 2), 192 (p = 3), 128 (p = 5). The loss
  ratio J₀^{3/2}√w₁/(log q)² is ~0.005 at every passing rung.
- **Part 2** verifies the bootstrap multiplier interval at
  s = q^{5/4}(log q)^{1/4}: width in log_p units, an exhibited
  t = p^k (k ≥ 1), and both derived conditions with explicit margins
  (log units; float error ~1e−12, margins ≥ 0.0033 — the small margins
  are the lattice-rounding gap of the power of p, bounded by log p).
- **Part 3** verifies the iteration constants and the budget quadratic
  2c_{k+1}² − 2c_k c_{k+1} + c_k² − 1 = 0 (residual < 1e−12); the
  deficit 1 − c_k is tracked by a cancellation-free recurrence past
  the double-precision floor at k = 4.
- **Part 4** verifies the averaging lower bound as an exact BigInt
  rational, increasing to 1.
- **Base identities re-run firsthand:** the `e4b47f8` replay
  (`frobenius-cluster-deficit.mjs`) gives
  `{ overlap: 380313, packing: 191817, controls: 20727 }`, byte-identical
  to the committed counts — the strip-overlap and budget identities
  the bootstrap builds on are intact.

**What is not checked.** The asymptotic conclusions (o(1) terms) are
not checkable at any computable q: J₀ ~ (log q)/(16 log log q) grows
so slowly that J₀ ≥ 2 needs log q ≳ 163 (q ≳ 2^235 for p = 2; first
passing ladder rung e = 256), and 1/√J₀ is still ~0.35 at J₀ = 8
(q ~ 2^1362). No finite-q
evidence for the deficit is claimed — this is consistent with the
fixed-characteristic scan (P6), which shows flat ratios ~1.0–1.8 at
s ≤ q^(5/4) for q ≤ 32 and therefore neither confirms nor contradicts
the theorems. The replay verifies the mechanism's arithmetic; the
asymptotic conclusion is the written proof above.

## 8. Implication for the amplification lane

- The Frobenius route is **not closed at q^(5/4)**. It contributes a
  strict Singer deficit at every scale below q^(3/2), with full 1/√2
  strength up to s ≤ q^{5/4}(log q)^{1/4} (Theorem B). The 5/4 wall
  was a wall for the Sidon-overlap input, not for the Frobenius
  mechanism.
- Its **ceiling is 3/2, exactly** (Theorem D, averaging). Nothing in
  the Frobenius mechanism can give a deficit at or beyond q^(3/2).
- The **practically useful part is Theorem B**. The iteration's
  constants past α = 11/8 are too close to 1 to matter for any
  amplification; they establish the envelope, not a usable bound.
- **No Erdős #30 bound follows from this alone.** The deficit is
  about Singer perfect difference sets; transferring it to general
  Sidon sets still needs the inverse-saturation bridge (three-defect
  identity, endpoint realizability, middle filling), which is a
  separate open piece. This note maps the Frobenius lane's exact
  envelope; it does not claim a #30 improvement.

## 9. Reproduction

```sh
git worktree list  # this branch: research/frobenius-beyond-5-4
node research/sidon-three-defect/frobenius-beyond-5-4.mjs   # exit 0, ~1 s
git show e4b47f8:research/sidon-three-defect/frobenius-cluster-deficit.mjs > /tmp/f.mjs
node /tmp/f.mjs   # { overlap: 380313, packing: 191817, controls: 20727 }
```

No Lean builds run (no Lean certification is claimed for this written
proof; certifying the asymptotic argument is a separate, large program).
No commits outside this branch; nothing merged.
