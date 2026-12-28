import EccentricPolyaEnergy

/-! A physical lower bound on the strict form index, with no spectral hypotheses. -/
noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 1600000

/-- Supremum of the dimensions of strictly negative trial spaces. -/
def index (dirichlet : Bool) (q : ℝ → ℝ) (a b : ℝ) : ℕ∞ :=
  ⨆ n : ℕ, ⨆ _ : Negative dirichlet q a b n, (n : ℕ∞)

variable {a b A B : ℝ} {n : ℕ}

/-- Isolate a closed strictly allowed subinterval without losing the strict
action margin. Real.sqrt vanishes on the forbidden region. -/
theorem trim (ab : a < b) (target : (n:ℝ)*π < ∫ t in a..b, √(A+B*t)) :
    ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧
      (∀ t ∈ Icc c d, 0 < A+B*t) ∧ (n:ℝ)*π < ∫ t in c..d, √(A+B*t) := by
  let f t := √(A+B*t)
  have cf : Continuous f := by unfold f; fun_prop
  let L := (∫ t in a..b, f t) - (n:ℝ)*π
  have hl : 0 < L := sub_pos.mpr target
  let ε := L/(2*(b-a))
  have ba := sub_pos.mpr ab
  have ep : 0 < ε := by unfold ε; positivity
  have budget : (b-a)*ε < L := by
    unfold ε
    field_simp
    linarith
  let S := Icc a b ∩ {t | ε ≤ f t}
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const cf)
  have small {x y : ℝ} (xy : x ≤ y) (bound : ∀ t ∈ Ioo x y, f t ≤ ε) :
      (∫ t in x..y, f t) ≤ (y-x)*ε := by
    have k := integral_mono_on_of_le_Ioo xy (cf.intervalIntegrable x y (μ := volume))
      (intervalIntegrable_const (c := ε)) bound
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using k
  have nn : 0 ≤ (n:ℝ)*π := by positivity
  have ne : S.Nonempty := by
    by_contra no
    have l := small ab.le (fun t ht => le_of_not_ge (fun h =>
      no ⟨t,Ioo_subset_Icc_self ht,h⟩))
    unfold L at budget
    linarith
  obtain ⟨c,hc,minc⟩ := compact.exists_isMinOn ne continuousOn_id
  obtain ⟨d,hd,maxd⟩ := compact.exists_isMaxOn ne continuousOn_id
  have cd : c ≤ d := minc hd
  have l := small hc.1.1 (fun t ht => le_of_not_ge (fun h =>
    ht.2.not_ge (show c ≤ t from minc (show t ∈ S from
      ⟨⟨ht.1.le,ht.2.le.trans hc.1.2⟩,h⟩))))
  have r := small hd.1.2 (fun t ht => le_of_not_ge (fun h =>
    ht.1.not_ge (show t ≤ d from maxd (show t ∈ S from
      ⟨⟨hd.1.1.trans ht.1.le,ht.2.le⟩,h⟩))))
  have int x y := cf.intervalIntegrable x y (μ := volume)
  have keep : (n:ℝ)*π < ∫ t in c..d, f t := by
    unfold L at budget
    linarith only [budget,l,r,integral_add_adjacent_intervals (int a c) (int c d),
      integral_add_adjacent_intervals (int a d) (int d b),mul_nonneg (sub_nonneg.mpr cd) ep.le]
  have strict := cd.lt_of_ne (fun e => by rw [e,integral_same] at keep; exact nn.not_gt keep)
  refine ⟨c,d,hc.1.1,strict,hd.1.2,?_,keep⟩
  intro t ht
  have pc : 0 < A+B*c := sqrt_pos.mp (ep.trans_le hc.2)
  have pd : 0 < A+B*d := sqrt_pos.mp (ep.trans_le hd.2)
  rcases le_total 0 B with p|p
  · exact pc.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.1 p))
  · exact pd.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_left ht.2 p))

theorem trialSpace (ab : a < b) (target : (n:ℝ)*π < ∫ t in a..b, √(A+B*t)) :
    Negative true (fun t => A+B*t) a b n := by
  obtain ⟨c,d,l,cd,r,pos,keep⟩ := trim ab target
  have cq : Continuous (fun t : ℝ => A+B*t) := by fun_prop
  obtain ⟨m⟩ := modes cd cq (d:=B) (fun t _ => by
    simpa using (((hasDerivAt_id' t).const_mul B).const_add A)) pos keep
  exact m.admissible cq l cd r

/-- C₀ = 1 for both endpoint choices. The integer statement is stronger
than the real inequality and has the strict rounding at exact multiples. -/
theorem affineIndex (A B : ℝ) (ab : a < b) (dirichlet : Bool) :
    (↑(⌈(∫ t in a..b, √(A+B*t))/π⌉₊ - 1 : ℕ) : ℕ∞) ≤
      index dirichlet (fun t => A+B*t) a b := by
  let r := (∫ t in a..b, √(A+B*t))/π
  let k := ⌈r⌉₊ - 1
  change (k:ℕ∞) ≤ _
  by_cases h : k = 0
  · simp [h]
  have lt : k < ⌈r⌉₊ := by unfold k at *; omega
  have tr := trialSpace ab ((lt_div_iff₀ pi_pos).mp (Nat.lt_ceil.mp lt))
  have bound : Negative dirichlet (fun t => A+B*t) a b k := by
    cases dirichlet
    · exact free tr
    · exact tr
  exact le_iSup_of_le k (le_iSup_of_le bound le_rfl)

/-- Real form for every finite upper bound on the index. -/
theorem affineC₀ (A B : ℝ) (ab : a < b) (dirichlet : Bool)
    (cap : index dirichlet (fun t => A+B*t) a b ≤ (n:ℕ∞)) :
    (∫ t in a..b, √(A+B*t))/π - 1 ≤ (n:ℝ) := by
  have u := ENat.natCast_le_natCast.mp ((affineIndex A B ab dirichlet).trans cap)
  rw [sub_le_iff_le_add,← Nat.cast_one,← Nat.cast_add,← Nat.ceil_le]
  omega

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.trialSpace
#print axioms EccentricPolya.Shoot.affineIndex
#print axioms EccentricPolya.Shoot.affineC₀
