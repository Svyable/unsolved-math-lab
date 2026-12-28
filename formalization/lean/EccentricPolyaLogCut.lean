import EccentricPolyaLogWeyl

noncomputable section
namespace EccentricPolya.Ring
open Real
variable {d r y C : ℝ} {k : ℕ}

/-- The low samples fit in the barrier budget even at C = 1. -/
theorem lowSamples (big : 10^7 ≤ y) (n : ℕ) (small : n ≤ 24*10^94) :
    |Disk.error (√(n:ℝ))|+3 ≤ y^7 := by
  have a := pow_le_pow_left₀ (by norm_num) big 7
  rcases le_total (√(n:ℝ)) 1 with h|h
  · linarith only [a,Disk.smallError (sqrt_nonneg _) h]
  have s : (n:ℝ) ≤ 24*10^94 := by exact_mod_cast small
  have t : √(n:ℝ) ≤ 49*10^46 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 49*10^46)
    rw [sq_sqrt (by positivity)]
    linarith only [s]
  linarith only [a,t,Disk.boundaryScale h]

def FarSamples (C : ℝ) : Prop :=
  ∀ n : ℕ, 24*10^94 < n →
    (|Disk.error (√(n:ℝ))|+3)^11 ≤ C^11*(√((n:ℝ)-1))^7

theorem farRegime (hr : 0 < r) (inside : |d| < 1-r) (kp : 1 ≤ k)
    (c : Coordinates d r) (large : 1 ≤ C) (sample : FarSamples C)
    (region : indexCap C ≤ k)
    (split : Restricts c (√((⌈4*(k:ℝ)/(1-r^2)⌉₊-1:ℕ):ℝ))) :
    (1-r^2)*c.mu k < 4*k := by
  apply gridRegime hr inside kp c large _ region split
  intro y big n le
  have cp : 0 < C := by linarith
  have yp : 0 < y := by linarith
  rcases le_or_gt n (24*10^94) with sm|gt
  · exact (lowSamples big n sm).trans (le_mul_of_one_le_left (by positivity) large)
  apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ (0:ℕ)) (by positivity : 0 ≤ C*y^7)
  rw [mul_pow,← pow_mul,show 7*11 = 11*7 from rfl,pow_mul]
  have e := sqrt_le_sqrt le
  rw [sqrt_sq (by positivity : 0 ≤ y^11)] at e
  exact (sample n gt).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sqrt_nonneg _) e 7) (by positivity))

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.lowSamples
#print axioms EccentricPolya.Ring.farRegime
