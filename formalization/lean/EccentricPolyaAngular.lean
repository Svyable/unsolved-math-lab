import EccentricPolyaBridge
import EccentricPolyaSchedule

namespace EccentricPolya.Analytic
noncomputable section

/-- Accumulate pairs of neighboring Fourier coefficients. The two
coordinates are weighted mass and weighted derivative energy. -/
def edges (a b : ℝ) (x : Nat → ℝ) : Nat → ℝ × ℝ
  | 0 => (0,0)
  | j+1 =>
    let p := edges a b x j
    let i := (j:ℝ)
    let u := x j
    let v := x (j+1)
    (p.1 + (a*(u^2+v^2) - 2*b*u*v),
     p.2 + (a*(i^2*u^2+(i+1)^2*v^2) - 2*b*i*(i+1)*u*v))

def weight (a b : ℝ) (n : Nat) (x : Nat → ℝ) :=
  (edges a b x n).1 + a*(x n)^2

def derivative (a b : ℝ) (n : Nat) (x : Nat → ℝ) :=
  (edges a b x n).2 + a*(n:ℝ)^2*(x n)^2

private theorem step (a b N i u v p q : ℝ) (hb : 0 ≤ b) (ha : b ≤ a)
    (bound : i*(i+1) ≤ N) (ih : q ≤ N*p + a*i*u^2) :
    q + (a*(i^2*u^2+(i+1)^2*v^2) - 2*b*i*(i+1)*u*v) ≤
      N*(p + (a*(u^2+v^2) - 2*b*u*v)) + a*(i+1)*v^2 := by
  have h := mul_nonneg (sub_nonneg.mpr bound)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (sq_nonneg u) (sq_nonneg v)))
      (mul_nonneg hb (sq_nonneg (u-v))))
  linarith only [h,ih]

/-- Weighted Bernstein bound for the cosine or sine coefficients.
The endpoint correction is exactly the boundary term in the induction. -/
theorem weighted {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (n : Nat) (x : Nat → ℝ) :
    derivative a b n x ≤ (n:ℝ)*(n+1) * weight a b n x := by
  have h : ∀ j : Nat, j ≤ n → (edges a b x j).2 ≤
      (n:ℝ)*(n+1)*(edges a b x j).1 + a*(j:ℝ)*(x j)^2 := by
    intro j
    induction j with
    | zero => intro _; simp [edges]
    | succ j ih =>
      intro hj
      have le : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
      have bound : (j:ℝ)*(j+1) ≤ (n:ℝ)*(n+1) := mul_le_mul le (by linarith)
        (by positivity) (by positivity)
      simp only [edges, Nat.cast_succ]
      exact step _ _ _ _ _ _ _ _ hb ha bound (ih (by omega))
  unfold derivative weight
  linarith only [h n le_rfl]

def cosine {n : Nat} (z : Coeff (n+1) × Coeff n) (j : Nat) :=
  if h : j < n+1 then z.1 ⟨j,h⟩ else 0

def sine {n : Nat} (z : Coeff (n+1) × Coeff n) : Nat → ℝ
  | 0 => 0
  | j+1 => if h : j < n then z.2 ⟨j,h⟩ else 0

/-- Physical input for angular trials, normalized by the full turn.
The nonconstant cosine and sine amplitudes are twice the stored coefficients. -/
structure Angular (k n : Nat) (r d μ : ℝ) where
  proj : (Coeff (n+1) × Coeff n) →ₗ[ℝ] Coeff k
  mass : Coeff (n+1) × Coeff n → ℝ
  energy : Coeff (n+1) × Coeff n → ℝ
  pos : ∀ z, z ≠ 0 → 0 < mass z
  gap : ∀ z, proj z = 0 → μ * mass z ≤ energy z
  radialMass : ∀ z, r * (weight (1-d^2-r^2) (2*r*d) n (cosine z) +
    weight (1-d^2-r^2) (2*r*d) n (sine z)) ≤ 2 * mass z
  radialEnergy : ∀ z, 2*r^2*energy z ≤
    derivative (1-d^2-r^2) (2*r*d) n (cosine z) +
    derivative (1-d^2-r^2) (2*r*d) n (sine z)

theorem angular {k : Nat} {r d μ : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (inside : d ≤ 1-r) (data : Angular k ((k+1)/2) r d μ) :
    r^3*μ ≤ (Window.charge k:ℝ) := by
  let n := (k+1)/2
  obtain ⟨z,ne,h⟩ := escape data.proj (by
    simp only [Coeff, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega)
  have hb : 0 ≤ 2*r*d := by positivity
  have ha : 2*r*d ≤ 1-d^2-r^2 := by nlinarith [mul_nonneg (show 0 ≤ 1-r-d by linarith) (show 0 ≤ 1+r+d by positivity)]
  have est := (data.radialEnergy z).trans
    (add_le_add (weighted hb ha n (cosine z)) (weighted hb ha n (sine z)))
  have gap := mul_le_mul_of_nonneg_left (data.gap z h) (by positivity : 0 ≤ 2*r^3)
  have low := mul_le_mul_of_nonneg_left (data.radialMass z)
    (by positivity : 0 ≤ (n:ℝ)*(n+1))
  have high := mul_le_mul_of_nonneg_left est hr.le
  apply le_of_mul_le_mul_right _ (data.pos z ne)
  change r^3*μ*data.mass z ≤ ((n*(n+1):Nat):ℝ)*data.mass z
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linarith only [low,high,gap]

end
end EccentricPolya.Analytic
#print axioms EccentricPolya.Analytic.weighted
#print axioms EccentricPolya.Analytic.angular
