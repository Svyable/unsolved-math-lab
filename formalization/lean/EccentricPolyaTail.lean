import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two disk counts suffice for the entire high-frequency argument.
D x counts unit-disk Neumann frequencies strictly below x, including zero
for x > 0. The analytic hypotheses are explicit. No PDE facts are postulated
as axioms. The variables x and ν are frequencies, not eigenvalues. -/
namespace EccentricPolya

def DiskEnvelope (D : ℝ → ℕ) (R C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    x^2 + (2-(1-R)/2)*x - C ≤ 4*(D x : ℝ) ∧
    4*(D x : ℝ) ≤ x^2 + (2+(1-R)/2)*x + C

/-- At x = √μₖ the exterior has at most k modes strictly below x,
including at a repeated eigenvalue. Cutting the disk adds the hole count. -/
theorem diskSubtraction {D : ℝ → ℕ} {R C r x : ℝ} {k : ℕ}
    (env : DiskEnvelope D R C) (hR : R < 1) (hr : 0 ≤ r) (hle : r ≤ R)
    (hx : 0 ≤ x) (cut : D x ≤ k + D (r*x)) :
    (1-r^2)*x^2 + (1-R)*x ≤ 4*(k : ℝ) + 2*C := by
  have hc : (D x : ℝ) ≤ (k : ℝ) + (D (r*x) : ℝ) := by exact_mod_cast cut
  have h₁ := (env x hx).1
  have h₂ := (env (r*x) (mul_nonneg hr hx)).2
  have h₃ := mul_nonneg (sub_nonneg.mpr hle) hx
  have h₄ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hR.le)
    (sub_nonneg.mpr (hle.trans hR.le))) hx
  linarith only [hc,h₁,h₂,h₃,h₄]

/-- Every possible violation lies in a displacement-independent frequency
window and in a finite index range computed from one disk count. -/
theorem violationWindow {D : ℝ → ℕ} {R C r x T : ℝ} {k : ℕ}
    (env : DiskEnvelope D R C) (hR : R < 1) (hr : 0 ≤ r) (hle : r ≤ R)
    (hx : 0 ≤ x) (cut : D x ≤ k + D (r*x))
    (hT : 2*C < (1-R)*T) (bad : 4*(k : ℝ) ≤ (1-r^2)*x^2) :
    x < T ∧ k < D T := by
  have h := diskSubtraction env hR hr hle hx cut
  have hxt : x < T := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hR.le)
    linarith
  have ht := hx.trans hxt.le
  have hd := (env T ht).1
  have hsq : x^2 ≤ T^2 := by nlinarith
  have hk : (k : ℝ) < (D T : ℝ) := by
    linarith only [hd, bad, hsq, hT, ht, mul_nonneg (hr.trans hle) ht,
      mul_nonneg (sq_nonneg r) (sq_nonneg x)]
  exact ⟨hxt, by exact_mod_cast hk⟩

/-- A single transfer principle for a shrinking hole (size = radius²)
or a moving center (size = absolute displacement). Only fixed-index
control is required. P restricts the admissible family. -/
theorem uniformStability {ι : Type*} (P : ι → Prop) (radius size : ι → ℝ)
    (ν : ι → ℕ → ℝ) (base : ℕ → ℝ)
    {D : ℝ → ℕ} {R C T : ℝ}
    (env : DiskEnvelope D R C) (hR : R < 1) (hT : 2*C < (1-R)*T)
    (geo : ∀ p, P p → 0 ≤ radius p ∧ radius p ≤ R ∧ 0 ≤ size p)
    (cut : ∀ p, P p → ∀ k : ℕ, 0 < k →
      0 ≤ ν p k ∧ D (ν p k) ≤ k + D (radius p * ν p k))
    (strict : ∀ k : ℕ, 0 < k → base k < 4*(k : ℝ))
    (transfer : ∀ k : ℕ, 0 < k → ∃ M : ℝ, 0 ≤ M ∧ ∀ p, P p →
      (1-(radius p)^2)*ν p k ^ 2 ≤ base k + M * size p * ν p k ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, P p → size p < δ → ∀ k : ℕ, 0 < k →
      (1-(radius p)^2)*ν p k ^ 2 < 4*(k : ℝ) := by
  have finite : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ p, P p → size p < δ →
      ∀ k : ℕ, 0 < k → k ≤ n → ν p k < T →
        (1-(radius p)^2)*ν p k ^ 2 < 4*(k : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, by positivity, ?_⟩
      intro p hp hs k hk hle
      exact False.elim ((not_lt_of_ge hle) hk)
    | succ n ih =>
      obtain ⟨δ,hδ,ih'⟩ := ih
      obtain ⟨M,hM,hm⟩ := transfer (n+1) (Nat.succ_pos _)
      have gap := sub_pos.mpr (strict (n+1) (Nat.succ_pos _))
      have den : 0 < M*T^2+1 := by positivity
      refine ⟨min δ ((4*((n+1 : ℕ) : ℝ)-base (n+1))/(M*T^2+1)),
        lt_min hδ (div_pos gap den), ?_⟩
      intro p hp hs k hk hle hx
      obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
      rcases Nat.eq_or_lt_of_le hle with he | hl
      · subst k
        have hν := (cut p hp (n+1) (Nat.succ_pos _)).1
        have sq : ν p (n+1)^2 ≤ T^2 := by nlinarith
        have sz := (geo p hp).2.2
        have cost := mul_le_mul_of_nonneg_left sq (mul_nonneg hM sz)
        have budget := (lt_div_iff₀ den).mp hs₂
        linarith only [hm p hp, cost, budget, sz]
      · exact ih' p hp hs₁ k hk (Nat.le_of_lt_succ hl) hx
  obtain ⟨δ,hδ,good⟩ := finite (D T)
  refine ⟨δ,hδ,?_⟩
  intro p hp hs k hk
  apply lt_of_not_ge
  intro bad
  obtain ⟨hr,hle,_⟩ := geo p hp
  obtain ⟨hx,hc⟩ := cut p hp k hk
  obtain ⟨ht,hi⟩ := violationWindow env hR hr hle hx hc hT bad
  exact (not_lt_of_ge bad) (good p hp hs k hk hi.le ht)


/-- If x² = q is a positive integer and J'_m(x)=0, then
x^n J_(m+n)(x)/J_m(x) starts at 1,m and follows this integer
recurrence. Decay below one in absolute value is already impossible. -/
theorem noDecayingRecurrence (q : ℤ) (hq : q ≠ 0) (coeff a : ℕ → ℤ)
    (ha : a 0 = 1)
    (step : ∀ n, a (n+2) = coeff n * a (n+1) - q * a n)
    (small : ∃ N, ∀ n ≥ N, -1 < a n ∧ a n < 1) : False := by
  have back : ∀ n, a n = 0 → a (n+1) = 0 → False := by
    intro n
    induction n with
    | zero =>
      intro hz
      rw [ha] at hz
      exact False.elim (one_ne_zero hz)
    | succ n ih =>
      intro h1 h2
      have he := step n
      rw [h1,h2,mul_zero,zero_sub] at he
      exact ih ((mul_eq_zero.mp (neg_eq_zero.mp he.symm)).resolve_left hq) h1
  obtain ⟨N,hN⟩ := small
  have hz : ∀ n ≥ N, a n = 0 := by
    intro n hn
    obtain ⟨hl,hu⟩ := hN n hn
    omega
  exact back N (hz N le_rfl) (hz (N+1) (Nat.le_succ _))

/-- Small round holes at arbitrary signed offsets. The transfer input is
the mass-loss estimate from restricting a fixed disk trial space.
No positive lower bound on the clearance occurs in this statement. -/
theorem smallHole {D : ℝ → ℕ} {R C T : ℝ} (ν : ℝ → ℝ → ℕ → ℝ) (μ : ℕ → ℝ)
    (env : DiskEnvelope D R C) (h0 : 0 < R) (hR : R < 1)
    (hT : 2*C < (1-R)*T)
    (cut : ∀ r d : ℝ, 0 < r → r ≤ R → |d| < 1-r → ∀ k : ℕ, 0 < k →
      0 ≤ ν r d k ∧ D (ν r d k) ≤ k + D (r*ν r d k))
    (strict : ∀ k : ℕ, 0 < k → μ k < 4*(k : ℝ))
    (restrictDisk : ∀ k : ℕ, 0 < k → ∃ M : ℝ, 0 ≤ M ∧ ∀ r d : ℝ,
      0 < r → r ≤ R → |d| < 1-r → (1-M*r^2)*ν r d k ^ 2 ≤ μ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r d : ℝ, 0 < r → r < δ → |d| < 1-r →
      ∀ k : ℕ, 0 < k → (1-r^2)*ν r d k ^ 2 < 4*(k : ℝ) := by
  let P : ℝ × ℝ → Prop := fun p => 0 < p.1 ∧ p.1 ≤ R ∧ |p.2| < 1-p.1
  have transfer : ∀ k : ℕ, 0 < k → ∃ M : ℝ, 0 ≤ M ∧ ∀ p, P p →
      (1-p.1^2)*ν p.1 p.2 k ^ 2 ≤ μ k + M*p.1*ν p.1 p.2 k ^ 2 := by
    intro k hk
    obtain ⟨M,hM,hm⟩ := restrictDisk k hk
    refine ⟨M,hM,?_⟩
    intro p hp
    obtain ⟨hr,hle,hd⟩ := hp
    have hs := sq_nonneg (ν p.1 p.2 k)
    have hc := mul_nonneg (mul_nonneg hM (mul_nonneg hr.le
      (sub_nonneg.mpr (hle.trans hR.le)))) hs
    linarith only [hm p.1 p.2 hr hle hd, hc, mul_nonneg (sq_nonneg p.1) hs]
  obtain ⟨δ,hδ,hg⟩ := uniformStability P Prod.fst Prod.fst
    (fun p => ν p.1 p.2) μ env hR hT
    (fun _ hp => ⟨hp.1.le,hp.2.1,hp.1.le⟩)
    (fun p hp => cut p.1 p.2 hp.1 hp.2.1 hp.2.2) strict transfer
  refine ⟨min δ R, lt_min hδ h0, ?_⟩
  intro r d hr hlt hd
  obtain ⟨hδ',hR'⟩ := lt_min_iff.mp hlt
  exact hg (r,d) ⟨hr,hR'.le,hd⟩ hδ'

end EccentricPolya
#print axioms EccentricPolya.diskSubtraction
#print axioms EccentricPolya.violationWindow
#print axioms EccentricPolya.uniformStability
#print axioms EccentricPolya.noDecayingRecurrence
#print axioms EccentricPolya.smallHole
