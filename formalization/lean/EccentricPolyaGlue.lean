import EccentricPolyaBox
noncomputable section
namespace EccentricPolya.Box
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 2400000

variable {a b c : ℝ} {U V W P U' V' P' : Field}

def join {α : Type} (b : ℝ) (f g : ℝ → α) (x : ℝ) := if x ≤ b then f x else g x

theorem joinInt {f g : ℝ → ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (l : IntervalIntegrable f volume a b) (r : IntervalIntegrable g volume b c) :
    IntervalIntegrable (join b f g) volume a c ∧
    (∫ x in a..c, join b f g x) = (∫ x in a..b, f x)+(∫ x in b..c, g x) := by
  have hl : EqOn (join b f g) f (Ioo a b) := fun x hx => if_pos hx.2.le
  have hr : EqOn (join b f g) g (Ioo b c) := fun x hx => if_neg hx.1.not_ge
  have i := l.congr_uIoo (g:=join b f g) (by rw [uIoo_of_le ab]; exact hl.symm)
  have j := r.congr_uIoo (g:=join b f g) (by rw [uIoo_of_le bc]; exact hr.symm)
  exact ⟨i.trans j,by rw [← integral_add_adjacent_intervals i j,
    integral_congr_Ioo_of_le ab hl,integral_congr_Ioo_of_le bc hr]⟩

theorem joinMeas (ab : a ≤ b) (bc : b ≤ c) (l : Joint a b P) (r : Joint b c P') :
    Joint a c (join b P P') := by
  unfold Joint
  rw [← Ioc_union_Ioc_eq_Ioc ab bc,Set.union_prod,aestronglyMeasurable_union_iff]
  constructor
  · exact AEStronglyMeasurable.congr l (ae_restrict_of_forall_mem
      (measurableSet_Ioc.prod measurableSet_Icc) (fun p hp => by
        simp [Function.uncurry,join,hp.1.2]))
  · exact AEStronglyMeasurable.congr r (ae_restrict_of_forall_mem
      (measurableSet_Ioc.prod measurableSet_Icc) (fun p hp => by
        simp [Function.uncurry,join,hp.1.1.not_ge]))

theorem joinTest (ab : a < b) (bc : b < c)
    (l : Test a b W U P V) (r : Test b c W U' P' V') :
    Test a c W (join b U U') (join b P P') (join b V V') ∧
    energy a c W (join b U U') (join b P P') (join b V V') =
      energy a b W U P V + energy b c W U' P' V' := by
  have left x (hx : x ≤ b) : join b U U' x = U x := if_pos hx
  have right x (hx : b ≤ x) : join b U U' x = U' x := by
    rcases hx.eq_or_lt with e|e
    · subst x; rw [left b le_rfl]; funext t; rw [(l.ends t).2,(r.ends t).1]
    exact if_neg e.not_ge
  have cu : ContinuousOn (join b U U').uncurry (strip a c) := by
    have cl : ContinuousOn (join b U U').uncurry (strip a b) :=
      l.cu.congr (fun x hx => congrFun (left _ hx.1.2) _)
    have cr : ContinuousOn (join b U U').uncurry (strip b c) :=
      r.cu.congr (fun x hx => congrFun (right _ hx.1.1) _)
    apply (cl.union_of_isClosed cr (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)).mono
    intro x hx
    rcases le_total x.1 b with h|h
    · exact .inl ⟨⟨hx.1.1,h⟩,hx.2⟩
    · exact .inr ⟨⟨h,hx.1.2⟩,hx.2⟩
  have eq : density W (join b U U') (join b P P') (join b V V') =
      join b (density W U P V) (density W U' P' V') := by
    funext x; by_cases h : x ≤ b <;> simp [density,join,h]
  obtain ⟨i,j⟩ := joinInt ab.le bc.le l.int r.int
  rw [← eq] at i j
  refine ⟨⟨cu,?_,?_,?_,?_,?_,i,joinMeas ab.le bc.le l.mp r.mp,joinMeas ab.le bc.le l.mv r.mv⟩,j⟩
  · intro t ht
    have L := l.dx t ht
    have R := r.dx t ht
    have ev : (fun x => join b P P' x t) = join b (fun x => P x t) (fun x => P' x t) := by
      funext x; simp [join,ite_apply]
    rw [ev]
    refine ⟨(joinInt ab.le bc.le L.1 R.1).1,?_,?_,?_⟩
    · rw [show (fun x => join b (fun x => P x t) (fun x => P' x t) x ^ 2) =
          join b (fun x => P x t^2) (fun x => P' x t^2) by
            funext x; by_cases h : x ≤ b <;> simp [join,h]]
      exact (joinInt ab.le bc.le L.2.1 R.2.1).1
    · exact cu.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,ht⟩)
    intro x hx
    dsimp only
    rw [left a ab.le]
    rcases le_total x b with h|h
    · rw [left x h,integral_congr_Ioo_of_le hx.1 (f:=join b (fun x => P x t) (fun x => P' x t)) (g:=fun y => P y t)
        (fun _ hy => if_pos (hy.2.le.trans h))]
      exact L.2.2.2 x ⟨hx.1,h⟩
    have k := R.1.mono_set (show uIcc b x ⊆ uIcc b c by
      rw [uIcc_of_le h,uIcc_of_le bc.le]; exact Icc_subset_Icc le_rfl hx.2)
    rw [right x h,(joinInt ab.le h L.1 k).2]
    have g := L.2.2.2 b (right_mem_Icc.mpr ab.le)
    have f := R.2.2.2 x ⟨h,hx.2⟩
    dsimp only at g f
    linarith only [g,f,(l.ends t).2,(r.ends t).1]
  · intro x hx
    by_cases h : x ≤ b
    · simpa only [join,if_pos h] using l.dy x ⟨hx.1,h⟩
    · simpa only [join,if_neg h] using r.dy x ⟨le_of_not_ge h,hx.2⟩
  · intro x hx
    by_cases h : x ≤ b
    · simpa only [join,if_pos h] using l.cp x ⟨hx.1,h⟩
    · simpa only [join,if_neg h] using r.cp x ⟨le_of_not_ge h,hx.2⟩
  · intro x hx
    by_cases h : x ≤ b
    · simpa only [join,if_pos h] using l.cv x ⟨hx.1,h⟩
    · simpa only [join,if_neg h] using r.cv x ⟨le_of_not_ge h,hx.2⟩
  · intro t; rw [left _ ab.le,right _ bc.le]; exact ⟨(l.ends t).1,(r.ends t).2⟩

theorem glue {n k : ℕ} (ab : a < b) (bc : b < c)
    (l : HasSpace a b W n) (r : HasSpace b c W k) : HasSpace a c W (n+k) := by
  obtain ⟨ι,fi,ci,Z,li,hi⟩ := l
  obtain ⟨κ,fk,ck,Y,lk,hk⟩ := r
  let L (z : ι ⊕ κ → ℝ) i := z (.inl i)
  let R (z : ι ⊕ κ → ℝ) i := z (.inr i)
  refine ⟨ι ⊕ κ,inferInstance,by simp [ci,ck],fun z => join b (Z (L z)) (Y (R z)),?_,?_⟩
  · intro z w d x t
    by_cases h : x ≤ b
    · simp only [join,if_pos h]; exact li (L z) (L w) d x t
    · simp only [join,if_neg h]; exact lk (R z) (R w) d x t
  intro z
  obtain ⟨p,v,t,nn,lt⟩ := hi (L z)
  obtain ⟨p',v',t',nn',lt'⟩ := hk (R z)
  obtain ⟨j,eq⟩ := joinTest ab bc t t'
  refine ⟨_,_,j,?_⟩
  rw [eq]
  refine ⟨add_nonpos nn nn',?_⟩
  intro nz
  by_cases h : L z = 0
  · have ne : R z ≠ 0 := fun e => nz (by
      funext i; cases i with
      | inl i => exact congrFun h i
      | inr i => exact congrFun e i)
    exact add_neg_of_nonpos_of_neg nn (lt' ne)
  exact add_neg_of_neg_of_nonpos (lt h) nn'

end EccentricPolya.Box
#print axioms EccentricPolya.Box.joinTest
#print axioms EccentricPolya.Box.glue
