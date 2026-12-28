import EccentricPolyaModes

noncomputable section
namespace EccentricPolya.Shoot
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000

def mix {n : ℕ} (z : Fin n → ℝ) (u : Fin n → ℝ → ℝ) (t : ℝ) := ∑ i, z i * u i t

def form (q : ℝ → ℝ) (a b : ℝ) (u v : ℝ → ℝ) :=
  ∫ t in a..b, (v t)^2-q t*(u t)^2

/-- H¹ via the absolutely continuous representative and its L² derivative. -/
def Sobolev (a b : ℝ) (u v : ℝ → ℝ) : Prop :=
  IntervalIntegrable v volume a b ∧ IntervalIntegrable (fun t => v t ^ 2) volume a b ∧
  ContinuousOn u (Icc a b) ∧ ∀ x ∈ Icc a b, u x = u a + ∫ t in a..x, v t

/-- Physical negative index at least n. Strict negativity for every nonzero
coefficient vector rules out linear dependence. Free data do not impose
a derivative trace on form-domain trials. -/
def Negative (dirichlet : Bool) (q : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ U V : Fin n → ℝ → ℝ, ∀ z : Fin n → ℝ,
    Sobolev a b (mix z U) (mix z V) ∧
    (dirichlet = true → mix z U a = 0 ∧ mix z U b = 0) ∧
    (z ≠ 0 → form q a b (mix z U) (mix z V) < 0)

variable {q : ℝ → ℝ} {a b c d : ℝ} {n : ℕ}

theorem free (h : Negative true q a b n) : Negative false q a b n := by
  obtain ⟨U,V,t⟩ := h
  exact ⟨U,V,fun z => ⟨(t z).1,by simp,(t z).2.2⟩⟩

namespace Modes
variable {D : Bool} (m : Modes q a b n D)

def U (i : Fin n) := (m.w i).u
def V (i : Fin n) := (m.w i).v

theorem expansion (z : Fin n → ℝ) (t : ℝ) :
    mix z m.V t ^ 2 - q t * mix z m.U t ^ 2 =
    ∑ i, ∑ j, (z i*z j)*m.pair i j t := by
  unfold mix U V pair
  rw [sq,sq,Finset.sum_mul_sum,Finset.sum_mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros; ring

theorem negative (ab : a < b) (cq : Continuous q) (z : Fin n → ℝ) (hz : z ≠ 0) :
    form q a b (mix z m.U) (mix z m.V) < 0 := by
  let g i j t := (z i*z j)*m.pair i j t
  have cg i j : ContinuousOn (g i j) (Icc a b) := continuousOn_const.mul
    (((m.w i).cv.mul (m.w j).cv).sub ((cq.continuousOn.mul (m.w i).cu).mul (m.w j).cu))
  have ig i j := (cg i j).intervalIntegrable_of_Icc ab.le (μ := volume)
  have row i : (∫ t in a..b, ∑ j, g i j t) =
      (z i)^2 * ∫ t in a..b, m.pair i i t := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => ig i j),Finset.sum_eq_single i]
    · unfold g
      rw [intervalIntegral.integral_const_mul,sq]
    · intro j _ ne
      unfold g
      rw [intervalIntegral.integral_const_mul,m.off ab cq ne.symm,mul_zero]
    · simp
  have ir i : IntervalIntegrable (fun t => ∑ j, g i j t) volume a b :=
    (continuousOn_finsetSum _ (fun j _ => cg i j)).intervalIntegrable_of_Icc ab.le
  unfold form
  simp_rw [m.expansion]
  change (∫ t in a..b, ∑ i, ∑ j, g i j t) < 0
  rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, g i j t) (fun i _ => ir i)]
  simp_rw [row]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (m.diag ab cq j).le)
    ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) (m.diag ab cq i)⟩

theorem regular (z : Fin n → ℝ) :
    ContinuousOn (mix z m.V) (Icc a b) ∧
    (∀ t ∈ Icc a b, HasDerivAt (mix z m.U) (mix z m.V t) t) := by
  refine ⟨continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (m.w i).cv),?_⟩
  intro t ht
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => z i*m.U i t)
    (A' := fun i => z i*m.V i t) (fun i _ => ((m.w i).du t ht).const_mul (z i))

end Modes

def extend (c d : ℝ) (u : ℝ → ℝ) := (Ioc c d).indicator u

theorem mix_extend (z : Fin n → ℝ) (U : Fin n → ℝ → ℝ) :
    mix z (fun i => extend c d (U i)) = extend c d (mix z U) := by
  funext t
  by_cases h : t ∈ Ioc c d <;> simp [extend,mix,h]

theorem form_extend (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) (u v : ℝ → ℝ) :
    form q a b (extend c d u) (extend c d v) = form q c d u v := by
  have e : (fun t => extend c d v t ^ 2 - q t * extend c d u t ^ 2) =
      (Ioc c d).indicator (fun t => v t ^ 2 - q t * u t ^ 2) := by
    funext t
    by_cases h : t ∈ Ioc c d <;> simp [extend,h]
  unfold form
  rw [e,integral_of_le (ac.trans (cd.trans db)),setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc ac db),integral_of_le cd]

theorem sobolev_extend (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b)
    {u v : ℝ → ℝ} (cv : ContinuousOn v (Icc c d))
    (du : ∀ t ∈ Icc c d, HasDerivAt u (v t) t) (l : u c = 0) (r : u d = 0) :
    Sobolev a b (extend c d u) (extend c d v) ∧ extend c d u a = 0 ∧ extend c d u b = 0 := by
  have ab := ac.trans (cd.trans db)
  have a0 : extend c d u a = 0 := indicator_of_notMem (fun h => h.1.not_ge ac) _
  have b0 : extend c d u b = 0 := by
    by_cases h : b ∈ Ioc c d
    · rw [extend,indicator_of_mem h,le_antisymm h.2 db,r]
    · exact indicator_of_notMem h _
  have integ {f : ℝ → ℝ} (cf : ContinuousOn f (Icc c d)) :
      IntervalIntegrable (extend c d f) volume a b :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le cd).mp
      (cf.intervalIntegrable_of_Icc cd)).integrable_indicator measurableSet_Ioc).intervalIntegrable
  have v2 : (fun t => extend c d v t ^ 2) = extend c d (fun t => v t ^ 2) := by
    funext t; by_cases h : t ∈ Ioc c d <;> simp [extend,h]
  have eq x (hx : x ∈ Icc a b) : extend c d u x = ∫ t in a..x, extend c d v t := by
    unfold extend
    rw [integral_of_le hx.1,setIntegral_indicator measurableSet_Ioc,
      Ioc_inter_Ioc,max_eq_right ac]
    rcases le_or_gt x c with h|h
    · rw [Ioc_eq_empty_of_le ((min_le_left _ _).trans h),setIntegral_empty]
      exact indicator_of_notMem (fun z => z.1.not_ge h) _
    have hmin := le_min h.le cd
    rw [← integral_of_le hmin,integral_eq_sub_of_hasDerivAt (f:=u)
      (fun t ht => du t (Icc_subset_Icc le_rfl (min_le_right x d) (by rwa [uIcc_of_le hmin] at ht)))
      ((cv.mono (Icc_subset_Icc le_rfl (min_le_right x d))).intervalIntegrable_of_Icc hmin),l,sub_zero]
    rcases le_or_gt x d with k|k
    · rw [min_eq_left k]; exact indicator_of_mem (show x ∈ Ioc c d from ⟨h,k⟩) u
    · rw [min_eq_right k.le,r]; exact indicator_of_notMem (fun z => k.not_ge z.2) _
  refine ⟨⟨integ cv,?_,?_,?_⟩,a0,b0⟩
  · rw [v2]; exact integ (cv.pow 2)
  · have k := continuousOn_primitive_interval' (integ cv) (a := a) (by
      rw [uIcc_of_le ab]; exact left_mem_Icc.mpr ab)
    rw [uIcc_of_le ab] at k
    exact k.congr eq
  · intro x hx; rw [a0,zero_add,eq x hx]

theorem Modes.admissible (m : Modes q c d n true) (cq : Continuous q)
    (ac : a ≤ c) (cd : c < d) (db : d ≤ b) : Negative true q a b n := by
  refine ⟨fun i => extend c d (m.U i),fun i => extend c d (m.V i),?_⟩
  intro z
  rw [mix_extend,mix_extend]
  obtain ⟨cv,du⟩ := m.regular z
  have l : mix z m.U c = 0 := Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (m.left i)
  have r : mix z m.U d = 0 := Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (m.right i)
  obtain ⟨h,e⟩ := sobolev_extend ac cd.le db cv du l r
  exact ⟨h,fun _ => e,fun hn => by rw [form_extend ac cd.le db]; exact m.negative cd cq z hn⟩

end EccentricPolya.Shoot
#print axioms EccentricPolya.Shoot.Modes.admissible
