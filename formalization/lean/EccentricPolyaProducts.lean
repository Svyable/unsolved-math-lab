import EccentricPolyaBox
noncomputable section
namespace EccentricPolya.Box
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 2400000

variable {a b A B : ℝ} {n : ℕ} {q : ℝ → ℝ}

theorem sumSq {ι : Type} (v : ι → ℝ → ℝ) (s : Finset ι)
    (h : ∀ i, IntervalIntegrable (v i) volume a b)
    (h2 : ∀ i, IntervalIntegrable (fun x => v i x^2) volume a b) :
    IntervalIntegrable (fun x => (∑ i ∈ s, v i x)^2) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ne ih =>
    simp only [Finset.sum_insert ne]
    have j := (h i).add (sumInt s (fun i _ => h i))
    apply (((h2 i).add ih).const_mul 2).mono_fun'
    · exact (show Continuous (fun x : ℝ => x^2) by fun_prop).comp_aestronglyMeasurable j.aestronglyMeasurable_restrict_uIoc
    apply Filter.Eventually.of_forall
    intro x
    dsimp
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [sq_nonneg (v i x-∑ j ∈ s, v j x)]

def expand (m : Modes q 0 1 n false) (u : Fin n → ℝ → ℝ) : Field :=
  fun x => mix (fun i => u i x) m.U

theorem jointMix (u w : Fin n → ℝ → ℝ) (iu : ∀ i, IntervalIntegrable (u i) volume a b)
    (cw : ∀ i, ContinuousOn (w i) (Icc 0 1)) :
    Joint a b (fun x => mix (fun i => u i x) w) := by
  unfold Joint
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  unfold Function.uncurry mix
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  exact (iu i).aestronglyMeasurable.comp_fst.mul
    ((cw i).aestronglyMeasurable measurableSet_Icc).comp_snd

theorem products (ab : a < b) (cq : Continuous q) (m : Modes q 0 1 n false)
    (u v : Fin n → ℝ → ℝ) (h : ∀ i, Sobolev a b (u i) (v i))
    (ends : ∀ i, u i a = 0 ∧ u i b = 0) :
    let F := fun x t => q t+(A+B*x)
    let U := expand m u
    let P := expand m v
    let V := fun x => mix (fun i => u i x) m.V
    Test a b F U P V ∧ energy a b F U P V =
      ∑ i, mass m i*form (fun x => A-m.E i+B*x) a b (u i) (v i) := by
  intro F U P V
  let g i x := mass m i*(v i x^2-(A-m.E i+B*x)*u i x^2)
  have eq : density F U P V = fun x => ∑ i, g i x := by
    funext x
    unfold density U P V expand F
    rw [rowEq m cq]
    exact Finset.sum_congr rfl fun i _ => by unfold g; ring
  have ig i : IntervalIntegrable (g i) volume a b :=
    ((h i).2.1.sub (((show Continuous (fun x => A-m.E i+B*x) by fun_prop).continuousOn.mul
      ((h i).2.2.1.pow 2)).intervalIntegrable_of_Icc ab.le)).const_mul _
  refine ⟨⟨?_,?_,fun x _ => (m.regular _).2,fun x _ => (mixC m _).1,
    fun x _ => (mixC m _).2,?_,by rw [eq]; exact sumInt _ (fun i _ => ig i),
    jointMix v m.U (fun i => (h i).1) (fun i => (m.w i).cu),
    jointMix u m.V (fun i => (h i).2.2.1.intervalIntegrable_of_Icc ab.le)
      (fun i => (m.w i).cv)⟩,?_⟩
  · refine continuousOn_finsetSum Finset.univ (f:=fun i (p : ℝ × ℝ) => u i p.1*m.U i p.2) ?_
    intro i _
    exact ((h i).2.2.1.comp continuousOn_fst (fun _ r => r.1)).mul
      ((m.w i).cu.comp continuousOn_snd (fun _ r => r.2))
  · intro t _
    let p i x := v i x*m.U i t
    have j i : IntervalIntegrable (p i) volume a b := (h i).1.mul_const _
    refine ⟨sumInt Finset.univ (fun i _ => j i),sumSq p Finset.univ j ?_,?_,?_⟩
    · intro i
      simp only [p,mul_pow]
      exact (h i).2.1.mul_const _
    · exact continuousOn_finsetSum Finset.univ (f:=fun i x => u i x*m.U i t) (fun i _ => (h i).2.2.1.mul continuousOn_const)
    · intro x hx
      have k i := (j i).mono_set (show uIcc a x ⊆ uIcc a b by
        rw [uIcc_of_le hx.1,uIcc_of_le ab.le]; exact Icc_subset_Icc le_rfl hx.2)
      unfold U P expand mix
      rw [intervalIntegral.integral_finsetSum (fun i _ => k i),← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [p]
      rw [intervalIntegral.integral_mul_const,(h i).2.2.2 x hx,add_mul]
  · intro t
    simp [U,expand,mix,fun i => (ends i).1,fun i => (ends i).2]
  · unfold energy
    rw [eq,intervalIntegral.integral_finsetSum (fun i _ => ig i)]
    exact Finset.sum_congr rfl fun i _ => by unfold g form; rw [intervalIntegral.integral_const_mul]

theorem separated (ab : a < b) (cq : Continuous q) (m : Modes q 0 1 n false)
    (k : Fin n → ℕ) (tr : ∀ i, Negative true (fun x => A-m.E i+B*x) a b (k i)) :
    HasSpace a b (fun x t => q t+(A+B*x)) (∑ i, k i) := by
  choose u v h using tr
  let r (z : (Σ i, Fin (k i)) → ℝ) (i : Fin n) (j : Fin (k i)) := z ⟨i,j⟩
  let U z i := mix (r z i) (u i)
  let V z i := mix (r z i) (v i)
  refine ⟨(Σ i, Fin (k i)),inferInstance,by simp [Fintype.card_sigma],fun z => expand m (U z),?_,?_⟩
  · intro z y c x t
    simp only [expand,U,mix,r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    simp only [← Finset.mul_sum,mul_assoc]
  intro z
  obtain ⟨test,eq⟩ := products (A:=A) (B:=B) ab cq m (U z) (V z)
    (fun i => (h i (r z i)).1) (fun i => (h i (r z i)).2.1 rfl)
  refine ⟨_,_,test,?_⟩
  rw [eq]
  have nn i (_ : i ∈ Finset.univ) :
      mass m i*form (fun x => A-m.E i+B*x) a b (U z i) (V z i) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (massPos m i).le
    by_cases e : r z i = 0
    · simp [U,V,e,mix,form]
    exact ((h i _).2.2 e).le
  refine ⟨Finset.sum_nonpos nn,?_⟩
  intro nz
  obtain ⟨⟨i,j⟩,ne⟩ := Function.ne_iff.mp nz
  exact Finset.sum_neg' nn ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg (massPos m i)
    ((h i _).2.2 (fun e => ne (congrFun (show r z i = 0 from e) j)))⟩

end EccentricPolya.Box
#print axioms EccentricPolya.Box.products
#print axioms EccentricPolya.Box.separated
