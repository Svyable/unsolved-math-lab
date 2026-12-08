import Mathlib

/-!
# Split-tail sandwich: elementary lemmas

Lemmas behind the middle-strip certificate of `research/hardy-matrix-upper/ALL-DIMENSIONS.md`
(commit 50767eb).  Only the finite, elementary steps are formalised here; the Gaussian
half-moment integral, the moment-extremum (triple) argument and the padded-dimension limit
are NOT formalised.
-/

open Real Finset

namespace SplitTail

/-! ## 1. Degrees-of-freedom monotonicity: `ℓ ↦ ℓ log (1 + a/ℓ)` is monotone. -/

theorem mul_log_one_add_div_mono {a l₁ l₂ : ℝ} (ha : 0 ≤ a) (h1 : 0 < l₁) (h12 : l₁ ≤ l₂) :
    l₁ * log (1 + a / l₁) ≤ l₂ * log (1 + a / l₂) := by
  have h2 : 0 < l₂ := lt_of_lt_of_le h1 h12
  set t := l₁ / l₂ with ht
  have ht0 : 0 ≤ t := div_nonneg h1.le h2.le
  have ht1 : t ≤ 1 := (div_le_one h2).2 h12
  have hx : (1 + a / l₁) ∈ Set.Ioi (0:ℝ) := by
    simp only [Set.mem_Ioi]; positivity
  have hy : (1:ℝ) ∈ Set.Ioi (0:ℝ) := by norm_num
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ht0 (by linarith : (0:ℝ) ≤ 1 - t)
    (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero] at hc
  have hcomb : t * (1 + a / l₁) + (1 - t) * 1 = 1 + a / l₂ := by
    rw [ht]; field_simp; ring
  rw [hcomb] at hc
  have := mul_le_mul_of_nonneg_left hc h2.le
  calc l₁ * log (1 + a / l₁) = l₂ * (t * log (1 + a / l₁)) := by
        rw [ht]; field_simp
    _ ≤ l₂ * log (1 + a / l₂) := this

/-- Laplace-transform form: lowering the (real) degrees of freedom `ℓ` of the scaled
chi-square `S χ²_ℓ / ℓ` enlarges its Laplace transform `(1 + 2uS/ℓ)^(-ℓ/2)`. -/
theorem chisq_laplace_antitone {c l₁ l₂ : ℝ} (hc : 0 ≤ c) (h1 : 0 < l₁) (h12 : l₁ ≤ l₂) :
    exp (-(l₂ / 2) * log (1 + c / l₂)) ≤ exp (-(l₁ / 2) * log (1 + c / l₁)) := by
  apply exp_le_exp.2
  have := mul_log_one_add_div_mono hc h1 h12
  nlinarith

/-! ## 2. Gamma (Jensen) tail comparison.

For `x i ≥ 0` with `X = Σ x i > 0`, `Y = Σ (x i)^2 > 0`:
`(X^2/Y) log (1 + Y/X) ≤ Σ log (1 + x i)`.
With `x i = 2 t β i` this is the displayed inequality
`Σ_(i>1) log(1+2tβᵢ) ≥ q⁻² log(1+2tSq²)` of ALL-DIMENSIONS.md §1. -/

/-- Pointwise Cauchy–Schwarz step: `X²/(X+sY) ≤ Σ xᵢ/(1+s xᵢ)`. -/
theorem cs_step {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) {v : ℝ}
    (hv : 0 ≤ v) (hX : 0 < ∑ i ∈ s, x i) :
    (∑ i ∈ s, x i) ^ 2 / (∑ i ∈ s, x i + v * ∑ i ∈ s, x i ^ 2) ≤
      ∑ i ∈ s, x i / (1 + v * x i) := by
  have hpos : ∀ i ∈ s, 0 < 1 + v * x i := fun i hi => by
    have := mul_nonneg hv (hx i hi); linarith
  have key := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => sqrt (x i / (1 + v * x i)))
    (fun i => sqrt (x i * (1 + v * x i)))
  have e1 : ∀ i ∈ s, sqrt (x i / (1 + v * x i)) * sqrt (x i * (1 + v * x i)) = x i := by
    intro i hi
    rw [← sqrt_mul (div_nonneg (hx i hi) (hpos i hi).le)]
    have hp := (hpos i hi).ne'
    have : x i / (1 + v * x i) * (x i * (1 + v * x i)) = x i ^ 2 := by
      rw [show x i / (1 + v * x i) * (x i * (1 + v * x i)) =
        x i ^ 2 * ((1 + v * x i) / (1 + v * x i)) by ring, div_self hp, mul_one]
    rw [this, sqrt_sq (hx i hi)]
  have e2 : ∀ i ∈ s, sqrt (x i / (1 + v * x i)) ^ 2 = x i / (1 + v * x i) := fun i hi =>
    sq_sqrt (div_nonneg (hx i hi) (hpos i hi).le)
  have e3 : ∀ i ∈ s, sqrt (x i * (1 + v * x i)) ^ 2 = x i + v * x i ^ 2 := by
    intro i hi; rw [sq_sqrt (mul_nonneg (hx i hi) (hpos i hi).le)]; ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
    Finset.sum_add_distrib, ← Finset.mul_sum] at key
  have hden : 0 < ∑ i ∈ s, x i + v * ∑ i ∈ s, x i ^ 2 := by
    have : 0 ≤ v * ∑ i ∈ s, x i ^ 2 := mul_nonneg hv (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith
  rw [div_le_iff₀ hden]; linarith

theorem tail_jensen {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hX : 0 < ∑ i ∈ s, x i) (hY : 0 < ∑ i ∈ s, x i ^ 2) :
    (∑ i ∈ s, x i) ^ 2 / (∑ i ∈ s, x i ^ 2) *
        log (1 + (∑ i ∈ s, x i ^ 2) / (∑ i ∈ s, x i)) ≤
      ∑ i ∈ s, log (1 + x i) := by
  set X := ∑ i ∈ s, x i
  set Y := ∑ i ∈ s, x i ^ 2
  -- φ(v) = Σ log(1+v xᵢ) - (X²/Y) log(1+vY/X) is monotone on [0,1].
  let φ : ℝ → ℝ := fun v => ∑ i ∈ s, log (1 + v * x i) - X ^ 2 / Y * log (1 + v * (Y / X))
  let φ' : ℝ → ℝ := fun v => ∑ i ∈ s, x i / (1 + v * x i) - X ^ 2 / Y * ((Y / X) / (1 + v * (Y / X)))
  have hYX : 0 < Y / X := div_pos hY hX
  have hD : Convex ℝ (Set.Ici (0:ℝ)) := convex_Ici 0
  have hderiv : ∀ v ∈ Set.Ici (0:ℝ), HasDerivAt φ (φ' v) v := by
    intro v hv
    have hv0 : (0:ℝ) ≤ v := hv
    have hs : HasDerivAt (fun v => ∑ i ∈ s, log (1 + v * x i))
        (∑ i ∈ s, x i / (1 + v * x i)) v := by
      apply HasDerivAt.fun_sum
      intro i hi
      have hp : 0 < 1 + v * x i := by have := mul_nonneg hv0 (hx i hi); linarith
      have h1 : HasDerivAt (fun v => 1 + v * x i) (x i) v := by
        simpa using ((hasDerivAt_id v).mul_const (x i)).const_add 1
      have := h1.log hp.ne'
      simpa [div_eq_mul_inv, mul_comm] using this
    have hp2 : 0 < 1 + v * (Y / X) := by have := mul_nonneg hv0 hYX.le; linarith
    have h2 : HasDerivAt (fun v => 1 + v * (Y / X)) (Y / X) v := by
      simpa using ((hasDerivAt_id v).mul_const (Y / X)).const_add 1
    have h3 := (h2.log hp2.ne').const_mul (X ^ 2 / Y)
    exact hs.sub h3
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg hD
    · intro v hv; exact (hderiv v hv).continuousAt.continuousWithinAt
    · intro v hv
      exact (hderiv v (interior_subset hv)).hasDerivWithinAt
    · intro v hv
      have hv0 : (0:ℝ) ≤ v := interior_subset hv
      have hcs := cs_step s x hx hv0 hX
      have : X ^ 2 / Y * ((Y / X) / (1 + v * (Y / X))) = X ^ 2 / (X + v * Y) := by
        field_simp
      show 0 ≤ ∑ i ∈ s, x i / (1 + v * x i) - X ^ 2 / Y * ((Y / X) / (1 + v * (Y / X)))
      rw [this]; linarith
  have h01 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp only [φ, zero_mul, add_zero, log_one, Finset.sum_const_zero, mul_zero, sub_zero,
    one_mul] at h01
  linarith

/-! ## 3. Affine dual enclosure (two Cauchy–Schwarz bounds).

For any probe weights `w ≥ 0` and trial amplitudes `a ≥ 0`, with `β ≥ 0`:
`(Σ aᵢ√βᵢ)^4 ≤ ((Σaᵢ²)² + 2Σaᵢ⁴) · (1 + 2Σwᵢ²) · (Σ βᵢ/(1+2wᵢ))²`.
No normalisation `Σ w = 1` is needed. -/

theorem cs_first {ι : Type*} (s : Finset ι) (a w : ι → ℝ) :
    (∑ i ∈ s, (1 + 2 * w i) * a i ^ 2) ^ 2 ≤
      ((∑ i ∈ s, a i ^ 2) ^ 2 + 2 * ∑ i ∈ s, a i ^ 4) * (1 + 2 * ∑ i ∈ s, w i ^ 2) := by
  set A := ∑ i ∈ s, a i ^ 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => sqrt 2 * a i ^ 2) (fun i => sqrt 2 * w i)
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e1 : ∑ i ∈ s, sqrt 2 * a i ^ 2 * (sqrt 2 * w i) = 2 * ∑ i ∈ s, w i * a i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have : sqrt 2 * a i ^ 2 * (sqrt 2 * w i) = sqrt 2 ^ 2 * (w i * a i ^ 2) := by ring
    rw [this, h2]
  have e2 : ∑ i ∈ s, (sqrt 2 * a i ^ 2) ^ 2 = 2 * ∑ i ∈ s, a i ^ 4 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, h2]; ring
  have e3 : ∑ i ∈ s, (sqrt 2 * w i) ^ 2 = 2 * ∑ i ∈ s, w i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, h2]
  rw [e1, e2, e3] at hcs
  have e4 : ∑ i ∈ s, (1 + 2 * w i) * a i ^ 2 = A + 2 * ∑ i ∈ s, w i * a i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [e4]
  set C := ∑ i ∈ s, w i * a i ^ 2
  set D := ∑ i ∈ s, a i ^ 4
  set W := ∑ i ∈ s, w i ^ 2
  -- (A·1 + 2C)² ≤ (A² + 2D)(1 + 2W) from (2C)² ≤ (2D)(2W)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by positivity
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb : 0 ≤ A ^ 2 * W + D := by positivity
  have hsq : (2 * A * C) ^ 2 ≤ (A ^ 2 * W + D) ^ 2 := by
    nlinarith [sq_nonneg (A ^ 2 * W - D), mul_le_mul_of_nonneg_left hcs (sq_nonneg A)]
  have hlin : 2 * A * C ≤ A ^ 2 * W + D := by
    nlinarith [sq_nonneg (2 * A * C + (A ^ 2 * W + D))]
  nlinarith [hlin, hcs]

theorem cs_second {ι : Type*} (s : Finset ι) (a w β : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hβ : ∀ i ∈ s, 0 ≤ β i) :
    (∑ i ∈ s, a i * sqrt (β i)) ^ 2 ≤
      (∑ i ∈ s, (1 + 2 * w i) * a i ^ 2) * ∑ i ∈ s, β i / (1 + 2 * w i) := by
  have hp : ∀ i ∈ s, 0 < 1 + 2 * w i := fun i hi => by linarith [hw i hi]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i * sqrt (1 + 2 * w i))
    (fun i => sqrt (β i) / sqrt (1 + 2 * w i))
  have e1 : ∀ i ∈ s, a i * sqrt (1 + 2 * w i) * (sqrt (β i) / sqrt (1 + 2 * w i)) =
      a i * sqrt (β i) := by
    intro i hi
    have : sqrt (1 + 2 * w i) ≠ 0 := (sqrt_pos.2 (hp i hi)).ne'
    field_simp
  have e2 : ∀ i ∈ s, (a i * sqrt (1 + 2 * w i)) ^ 2 = (1 + 2 * w i) * a i ^ 2 := by
    intro i hi; rw [mul_pow, sq_sqrt (hp i hi).le]; ring
  have e3 : ∀ i ∈ s, (sqrt (β i) / sqrt (1 + 2 * w i)) ^ 2 = β i / (1 + 2 * w i) := by
    intro i hi; rw [div_pow, sq_sqrt (hβ i hi), sq_sqrt (hp i hi).le]
  rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at hcs

theorem dual_probe_bound {ι : Type*} (s : Finset ι) (a w β : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hβ : ∀ i ∈ s, 0 ≤ β i) :
    (∑ i ∈ s, a i * sqrt (β i)) ^ 4 ≤
      ((∑ i ∈ s, a i ^ 2) ^ 2 + 2 * ∑ i ∈ s, a i ^ 4) * (1 + 2 * ∑ i ∈ s, w i ^ 2) *
        (∑ i ∈ s, β i / (1 + 2 * w i)) ^ 2 := by
  have h2 := cs_second s a w β hw hβ
  have h1 := cs_first s a w
  set P := ∑ i ∈ s, (1 + 2 * w i) * a i ^ 2
  set T := ∑ i ∈ s, β i / (1 + 2 * w i)
  have hT : 0 ≤ T := Finset.sum_nonneg fun i hi =>
    div_nonneg (hβ i hi) (by linarith [hw i hi])
  have hL : 0 ≤ (∑ i ∈ s, a i * sqrt (β i)) ^ 2 := sq_nonneg _
  calc (∑ i ∈ s, a i * sqrt (β i)) ^ 4 = ((∑ i ∈ s, a i * sqrt (β i)) ^ 2) ^ 2 := by ring
    _ ≤ (P * T) ^ 2 := pow_le_pow_left₀ hL h2 2
    _ = P ^ 2 * T ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg T)

/-- Normalised form used by the certificate: if the trial `a` lies in the Gaussian `H⁴` unit
ball, `(Σa²)² + 2Σa⁴ ≤ 1`, its pairing is bounded by the probe expression. -/
theorem dual_probe_bound_unit {ι : Type*} (s : Finset ι) (a w β : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hβ : ∀ i ∈ s, 0 ≤ β i)
    (ha : (∑ i ∈ s, a i ^ 2) ^ 2 + 2 * ∑ i ∈ s, a i ^ 4 ≤ 1) :
    (∑ i ∈ s, a i * sqrt (β i)) ^ 4 ≤
      (1 + 2 * ∑ i ∈ s, w i ^ 2) * (∑ i ∈ s, β i / (1 + 2 * w i)) ^ 2 := by
  have := dual_probe_bound s a w β hw hβ
  have hW : 0 ≤ (1 + 2 * ∑ i ∈ s, w i ^ 2) * (∑ i ∈ s, β i / (1 + 2 * w i)) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  calc _ ≤ _ := this
    _ = ((∑ i ∈ s, a i ^ 2) ^ 2 + 2 * ∑ i ∈ s, a i ^ 4) *
          ((1 + 2 * ∑ i ∈ s, w i ^ 2) * (∑ i ∈ s, β i / (1 + 2 * w i)) ^ 2) := by ring
    _ ≤ 1 * ((1 + 2 * ∑ i ∈ s, w i ^ 2) * (∑ i ∈ s, β i / (1 + 2 * w i)) ^ 2) :=
        mul_le_mul_of_nonneg_right ha hW
    _ = _ := one_mul _

/-! ## 4. The limiting bracket: monotone in `q`, affine in `m`. -/

/-- `m/(1+2x) + S q/(1+2y) + S(1-q)` with `S = 1 - m`. -/
noncomputable def bracket (x y m q : ℝ) : ℝ :=
  m / (1 + 2 * x) + (1 - m) * q / (1 + 2 * y) + (1 - m) * (1 - q)

theorem bracket_antitone_q {x y m q₀ q : ℝ} (hy : 0 ≤ y) (hm : m ≤ 1) (hq : q₀ ≤ q) :
    bracket x y m q ≤ bracket x y m q₀ := by
  unfold bracket
  have hpy : 0 < 1 + 2 * y := by linarith
  have hk : 1 / (1 + 2 * y) ≤ 1 := by rw [div_le_one hpy]; linarith
  have : (1 - m) * q / (1 + 2 * y) + (1 - m) * (1 - q) =
      (1 - m) * (1 - q * (1 - 1 / (1 + 2 * y))) := by field_simp; ring
  have h0 : (1 - m) * q₀ / (1 + 2 * y) + (1 - m) * (1 - q₀) =
      (1 - m) * (1 - q₀ * (1 - 1 / (1 + 2 * y))) := by field_simp; ring
  have hS : 0 ≤ 1 - m := by linarith
  have hc : 0 ≤ 1 - 1 / (1 + 2 * y) := by linarith
  have : (1 - m) * (1 - q * (1 - 1 / (1 + 2 * y))) ≤ (1 - m) * (1 - q₀ * (1 - 1 / (1 + 2 * y))) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hS
  linarith

theorem bracket_affine_m (x y q m₀ m₁ t : ℝ) :
    bracket x y ((1 - t) * m₀ + t * m₁) q = (1 - t) * bracket x y m₀ q + t * bracket x y m₁ q := by
  unfold bracket; ring

/-- On `m ∈ [m₀,m₁]` the bracket is bounded by its larger endpoint value. -/
theorem bracket_le_max_endpoints {x y q m₀ m₁ m : ℝ} (h0 : m₀ ≤ m) (h1 : m ≤ m₁) :
    bracket x y m q ≤ max (bracket x y m₀ q) (bracket x y m₁ q) := by
  rcases eq_or_lt_of_le (h0.trans h1) with h | hlt
  · have : m = m₀ := le_antisymm (h ▸ h1) h0
    subst this; exact le_max_left _ _
  · set t := (m - m₀) / (m₁ - m₀)
    have hd : 0 < m₁ - m₀ := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    have hm : m = (1 - t) * m₀ + t * m₁ := by
      simp only [t]; field_simp; ring
    rw [hm, bracket_affine_m]
    have := le_max_left (bracket x y m₀ q) (bracket x y m₁ q)
    have := le_max_right (bracket x y m₀ q) (bracket x y m₁ q)
    nlinarith

/-! ## 5. Concavity in `m` of the comparison half-moment integrand. -/

/-- Pointwise: `√(m u + (1-m) v)` is concave in `m` (for `u, v ≥ 0`), so on an `m`-interval
its value dominates the convex combination of the endpoint values. Integrating this
pointwise inequality gives the `min` over the two `m`-endpoints used by the checker. -/
theorem sqrt_affine_concave {u v m₀ m₁ t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hm0 : 0 ≤ m₀)
    (hm0' : m₀ ≤ 1) (hm1 : 0 ≤ m₁) (hm1' : m₁ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * sqrt (m₀ * u + (1 - m₀) * v) + t * sqrt (m₁ * u + (1 - m₁) * v) ≤
      sqrt (((1 - t) * m₀ + t * m₁) * u + (1 - ((1 - t) * m₀ + t * m₁)) * v) := by
  have hA : 0 ≤ m₀ * u + (1 - m₀) * v := by
    have := mul_nonneg hm0 hu; have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - m₀) hv; linarith
  have hB : 0 ≤ m₁ * u + (1 - m₁) * v := by
    have := mul_nonneg hm1 hu; have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - m₁) hv; linarith
  have harg : ((1 - t) * m₀ + t * m₁) * u + (1 - ((1 - t) * m₀ + t * m₁)) * v =
      (1 - t) * (m₀ * u + (1 - m₀) * v) + t * (m₁ * u + (1 - m₁) * v) := by ring
  rw [harg]
  have hc := (strictConcaveOn_sqrt.concaveOn).2 (Set.mem_Ici.2 hA) (Set.mem_Ici.2 hB)
    (by linarith : (0:ℝ) ≤ 1 - t) ht0 (by ring)
  simpa [smul_eq_mul] using hc

theorem convex_comb_ge_min {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ (1 - t) * a + t * b := by
  have := min_le_left a b; have := min_le_right a b; nlinarith

/-! ## 6. The sandwich lemma and the necessary cap condition. -/

/-- If `Φ⁴ ≤ U` (dual upper bound), `L ≤ h` with `0 ≤ L` (half-moment lower bound) and the
certificate inequality `F⁴ U ≤ L⁴` holds, then `F Φ ≤ h`. -/
theorem sandwich {F Φ U L h : ℝ} (hF : 0 ≤ F) (hΦ : 0 ≤ Φ) (hL : 0 ≤ L) (hLh : L ≤ h)
    (hU : Φ ^ 4 ≤ U) (hcert : F ^ 4 * U ≤ L ^ 4) : F * Φ ≤ h := by
  have h4 : (F * Φ) ^ 4 ≤ L ^ 4 := by
    calc (F * Φ) ^ 4 = F ^ 4 * Φ ^ 4 := by ring
      _ ≤ F ^ 4 * U := mul_le_mul_of_nonneg_left hU (by positivity)
      _ ≤ L ^ 4 := hcert
  have : F * Φ ≤ L := (pow_le_pow_iff_left₀ (mul_nonneg hF hΦ) hL (by norm_num)).1 h4
  linarith

/-- Tail entries bounded by the top entry: `Σ_(i∈t) βᵢ² ≤ m Σ_(i∈t) βᵢ`. This is the
necessary condition `q² S ≤ m` used to prune boxes. -/
theorem tail_sq_le_max_mul_mass {ι : Type*} (t : Finset ι) (β : ι → ℝ) {m : ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ β i) (hm : ∀ i ∈ t, β i ≤ m) :
    ∑ i ∈ t, β i ^ 2 ≤ m * ∑ i ∈ t, β i := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]; exact mul_le_mul_of_nonneg_right (hm i hi) (h0 i hi)

/-- The tail statistic `q = √Q/S` satisfies `q ≤ 1` (since `Σβᵢ² ≤ (Σβᵢ)²`). -/
theorem tail_sq_le_sq_mass {ι : Type*} (t : Finset ι) (β : ι → ℝ) (h0 : ∀ i ∈ t, 0 ≤ β i) :
    ∑ i ∈ t, β i ^ 2 ≤ (∑ i ∈ t, β i) ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg h0

end SplitTail

