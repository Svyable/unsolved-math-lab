import MomentFreeze
import MomentRigidity
import ChebyshevFamily

namespace NovelFreeVariants

/-- Scaled shifted monic Chebyshev cubic, bounded by H³ on [0,H]. -/
def chebCubic (H x : ℤ) : ℤ := 32*x^3-48*H*x^2+18*H^2*x-H^3

theorem chebCubic_bounds (H x : ℤ) (hx : 0 ≤ x) (hxH : x ≤ H) :
    -H^3 ≤ chebCubic H x ∧ chebCubic H x ≤ H^3 := by
  have hlo : 0 ≤ 2*x*(4*x-3*H)^2 :=
    mul_nonneg (by omega) (sq_nonneg _)
  have hhi : 0 ≤ 2*(H-x)*(4*x-H)^2 :=
    mul_nonneg (by omega) (sq_nonneg _)
  unfold chebCubic
  constructor <;> nlinarith only [hlo, hhi]

theorem square_mod_two (x : ℤ) : x^2 % 2 = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [pow_two, Int.mul_emod, h]

/-- Exact Chebyshev gap once the first moment is frozen and the second differs. -/
theorem cubic_chebyshev_gap (N H a b c d e f : ℤ)
    (hN : 0 ≤ N)
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) (hc : 0 ≤ c ∧ c ≤ H)
    (hd : 0 ≤ d ∧ d ≤ H) (he : 0 ≤ e ∧ e ≤ H) (hf : 0 ≤ f ∧ f ≤ H)
    (hs : a+b+c = d+e+f)
    (hsq : a^2+b^2+c^2 ≠ d^2+e^2+f^2)
    (hcollision : (N+a)^3+(N+b)^3+(N+c)^3 = (N+d)^3+(N+e)^3+(N+f)^3) :
    32*N+16*H ≤ H^3 := by
  let D : ℤ := a^2+b^2+c^2-(d^2+e^2+f^2)
  have hD : a^2+b^2+c^2-(d^2+e^2+f^2) = D := rfl
  have hDne : D ≠ 0 := by dsimp [D]; omega
  have hDpar : D % 2 = 0 := by
    have hma := square_mod_two a
    have hmb := square_mod_two b
    have hmc := square_mod_two c
    have hmd := square_mod_two d
    have hme := square_mod_two e
    have hmf := square_mod_two f
    omega
  have hDgap : D ≤ -2 ∨ 2 ≤ D := by omega
  have hH : 0 ≤ H := le_trans ha.1 ha.2
  have hcoef : 0 ≤ 96*N+48*H := by omega
  have hqa := chebCubic_bounds H a ha.1 ha.2
  have hqb := chebCubic_bounds H b hb.1 hb.2
  have hqc := chebCubic_bounds H c hc.1 hc.2
  have hqd := chebCubic_bounds H d hd.1 hd.2
  have hqe := chebCubic_bounds H e he.1 he.2
  have hqf := chebCubic_bounds H f hf.1 hf.2
  have hlow : -(6*H^3) ≤
      chebCubic H a+chebCubic H b+chebCubic H c-
        (chebCubic H d+chebCubic H e+chebCubic H f) := by
    linarith only [hqa.1, hqb.1, hqc.1, hqd.2, hqe.2, hqf.2]
  have hhigh :
      chebCubic H a+chebCubic H b+chebCubic H c-
        (chebCubic H d+chebCubic H e+chebCubic H f) ≤ 6*H^3 := by
    linarith only [hqa.2, hqb.2, hqc.2, hqd.1, hqe.1, hqf.1]
  have hident :
      chebCubic H a+chebCubic H b+chebCubic H c-
        (chebCubic H d+chebCubic H e+chebCubic H f)+(96*N+48*H)*D = 0 := by
    unfold chebCubic
    linear_combination 32*hcollision + (18*H^2-96*N^2)*hs - (96*N+48*H)*hD
  rcases hDgap with hneg | hpos
  · have hmul : 0 ≤ (96*N+48*H)*(-D-2) :=
      mul_nonneg hcoef (by omega)
    nlinarith only [hhigh, hident, hmul]
  · have hmul : 0 ≤ (96*N+48*H)*(D-2) :=
      mul_nonneg hcoef (by omega)
    nlinarith only [hlow, hident, hmul]

/-- Actual distinct sorted offset triples: no unproved moment condition remains. -/
theorem cubic_collision_width_gap (N H a b c d e f : ℤ)
    (hN : 0 ≤ N)
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) (hc : 0 ≤ c ∧ c ≤ H)
    (hd : 0 ≤ d ∧ d ≤ H) (he : 0 ≤ e ∧ e ≤ H) (hf : 0 ≤ f ∧ f ≤ H)
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) (hef : e ≤ f)
    (hne : a ≠ d ∨ b ≠ e ∨ c ≠ f)
    (hscale : 3*N*H^2+H^3 < N^2)
    (hcollision : (N+a)^3+(N+b)^3+(N+c)^3 = (N+d)^3+(N+e)^3+(N+f)^3) :
    32*N+16*H ≤ H^3 := by
  have hs := cubic_offset_sum_freeze N H a b c d e f
    hN ha hb hc hd he hf hscale hcollision
  have hsq : a^2+b^2+c^2 ≠ d^2+e^2+f^2 := by
    intro hsquare
    have hcubes : a^3+b^3+c^3 = d^3+e^3+f^3 := by
      linear_combination hcollision - 3*N^2*hs - 3*N*hsquare
    obtain ⟨had, hbe, hcf⟩ := three_moments_sorted_unique a b c d e f
      hab hbc hde hef hs hsquare hcubes
    rcases hne with hh | hh | hh <;> contradiction
  exact cubic_chebyshev_gap N H a b c d e f hN ha hb hc hd he hf hs hsq hcollision

/-- Unconditional finite width alternative for actual cube collisions. -/
theorem cubic_collision_width_dichotomy (N H : ℤ) (hN : 0 ≤ N)
    (h : ThreeCubeCollision N H) :
    N^2 ≤ 3*N*H^2+H^3 ∨ 32*N+16*H ≤ H^3 := by
  by_cases hs : 3*N*H^2+H^3 < N^2
  · right
    obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcollision⟩ := h
    apply cubic_collision_width_gap N H (a-N) (b-N) (c-N) (d-N) (e-N) (f-N)
      hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hs
    convert hcollision using 1 <;> ring
  · exact Or.inl (by omega)

/-- An explicit eventual lower bound, with no asymptotic or moment premise. -/
theorem cubic_collision_eventual_lower (N H : ℤ) (hN : 27680 ≤ N)
    (h : ThreeCubeCollision N H) : 32*N ≤ H^3 := by
  have hH : 0 ≤ H := by
    obtain ⟨a,b,c,d,e,f,ha,hab,hbc,hc,hd,hde,hef,hf,hne,hcollision⟩ := h
    omega
  have hN0 : 0 ≤ N := by omega
  rcases cubic_collision_width_dichotomy N H hN0 h with hlarge | hgap
  · by_contra hn
    have hcube : H^3 < 32*N := by omega
    have hNlt : N < 3*H^2+32 := by
      by_contra hnot
      have hm : 0 ≤ N*(N-(3*H^2+32)) := mul_nonneg hN0 (by omega)
      nlinarith only [hlarge, hcube, hm]
    have hbound : H^3 < 96*H^2+1024 := by
      linarith only [hcube, hNlt]
    by_cases hsmall : H ≤ 96
    · have hm : 0 ≤ (96-H)*(96+H) := mul_nonneg (by omega) (by omega)
      have hsq : H^2 ≤ 9216 := by nlinarith only [hm]
      nlinarith only [hNlt, hsq, hN]
    · have h97 : 97 ≤ H := by omega
      have hm : 0 ≤ (H-97)*(H+97) := mul_nonneg (by omega) (by omega)
      have hsq : 9409 ≤ H^2 := by nlinarith only [hm]
      have hm3 : 0 ≤ H^2*(H-97) := mul_nonneg (sq_nonneg H) (by omega)
      nlinarith only [hbound, hsq, hm3]
  · nlinarith only [hgap, hH]

#print axioms cubic_collision_eventual_lower

/-- A valid collision refutes replacing +16H by +24H in the universal bound. -/
theorem stronger_linear_term_falsifier :
    ThreeCubeCollision 1 5 ∧ ¬ (32*(1:ℤ)+24*5 ≤ 5^3) := by
  constructor
  · refine ⟨2,3,6,1,5,5,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num
  · norm_num

#print axioms chebCubic_bounds
#print axioms square_mod_two
#print axioms cubic_chebyshev_gap
#print axioms cubic_collision_width_gap
#print axioms cubic_collision_width_dichotomy
#print axioms stronger_linear_term_falsifier
end NovelFreeVariants
