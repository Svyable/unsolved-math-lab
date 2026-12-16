import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

open Filter Topology

/-!
# Cluster D flip core — Erdős 652 reduction

Exact bridge, classical: a square-root lower bound on the admissible-constant
sequence `alpha` (FC `Erdos652.alpha`, pin
`google-deepmind/formal-conjectures@599cfdfc`) forces the headline
`Tendsto alpha atTop atTop`. This does NOT prove the lower bound itself
(Mathialagan 2021, FC `erdos_652.variants.kth_lower_bound` / `order_sqrt`);
it certifies that the lower bound is the only remaining obligation for the
headline, given `alpha k ≥ c * sqrt k` eventually for some `c > 0`.

Boundary falsifier: `c = 0` does not suffice (`alpha ≡ 0` satisfies
`0 * sqrt k ≤ alpha k` but does not tend to infinity) — see `check_cluster_d.py`.
-/

/-- Erdős 652 reduction core: `c * sqrt k ≤ alpha k` eventually, `c > 0`,
implies `alpha → ∞`. -/
theorem tendsto_of_sqrt_le {alpha : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k : ℕ in atTop, c * Real.sqrt k ≤ alpha k) :
    Tendsto alpha atTop atTop := by
  apply tendsto_atTop_mono' atTop h
  have h1 : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact h1.const_mul_atTop hc

/-- Corollary in the exact shape of FC `erdos_652.variants.order_sqrt`'s
lower half: `c * sqrt k ≤ alpha k` for all large `k` gives the headline.
The upper half (`alpha k ≤ C * sqrt k`, Elekes) is not needed for divergence. -/
theorem tendsto_of_order_sqrt_lower {alpha : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k : ℕ in atTop, c * Real.sqrt k ≤ alpha k ∧ alpha k ≤ C * Real.sqrt k) :
    Tendsto alpha atTop atTop :=
  tendsto_of_sqrt_le hc (h.mono fun _ hk => hk.1)

#print axioms tendsto_of_sqrt_le
#print axioms tendsto_of_order_sqrt_lower
