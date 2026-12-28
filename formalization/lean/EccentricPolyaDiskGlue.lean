import EccentricPolyaDiskUpper
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

open Box
variable {c : ℝ} {u v w p : ℝ → ℝ}
structure Piece (m : ℕ) (a b : ℝ) (u v : ℝ → ℝ) : Prop where
  reg : Sobolev a b u v
  l : u a = 0
  r : u b = 0
  ang : IntervalIntegrable (angular m u) volume a b

theorem Piece.int (h : Piece m a b u v) (ab : a ≤ b) (x : ℝ) :
    IntervalIntegrable (density m x u v) volume a b := by
  have kinetic : IntervalIntegrable (fun s => s*v s^2) volume a b :=
    h.reg.2.1.continuousOn_mul continuousOn_id
  have mass : IntervalIntegrable (fun s => s*u s^2) volume a b :=
    (continuousOn_id.mul (h.reg.2.2.1.pow 2)).intervalIntegrable_of_Icc ab
  exact (kinetic.add h.ang).sub (mass.const_mul _)

theorem appendPiece (x : ℝ) (ab : a ≤ b) (bc : b ≤ c)
    (L : Piece m a b u v) (R : Piece m b c w p) :
    Piece m a c (join b u w) (join b v p) ∧
    (∫ t in a..c, density m x (join b u w) (join b v p) t) =
      (∫ t in a..b, density m x u v t)+(∫ t in b..c, density m x w p t) := by
  have left t (h : t ≤ b) : join b u w t = u t := if_pos h
  have right t (h : b ≤ t) : join b u w t = w t := by
    rcases h.eq_or_lt with e|e
    · subst t; rw [left b le_rfl,L.r,R.l]
    exact if_neg e.not_ge
  have iv := (joinInt ab bc L.reg.1 R.reg.1).1
  have ft t (ht : t ∈ Icc a c) : join b u w t = ∫ s in a..t, join b v p s := by
    rcases le_total t b with h|h
    · rw [left t h,integral_congr_Ioo_of_le ht.1 (f:=join b v p) (g:=v)
        (fun _ hy => if_pos (hy.2.le.trans h))]
      simpa [L.l] using L.reg.2.2.2 t ⟨ht.1,h⟩
    have i := R.reg.1.mono_set (show uIcc b t ⊆ uIcc b c by
      rw [uIcc_of_le h,uIcc_of_le bc]; exact Icc_subset_Icc le_rfl ht.2)
    rw [right t h,(joinInt ab h L.reg.1 i).2]
    linarith only [L.reg.2.2.2 b ⟨ab,le_rfl⟩,R.reg.2.2.2 t ⟨h,ht.2⟩,L.l,L.r,R.l]
  have ac := ab.trans bc
  refine ⟨⟨⟨iv,?_,?_,?_⟩,by rw [left a ab,L.l],by rw [right c bc,R.r],?_⟩,?_⟩
  · rw [show (fun t => join b v p t ^ 2) = join b (fun t => v t^2) (fun t => p t^2) by
      funext t; by_cases h : t ≤ b <;> simp [join,h]]
    exact (joinInt ab bc L.reg.2.1 R.reg.2.1).1
  · have cc := continuousOn_primitive_interval' iv (a:=a) (by
      rw [uIcc_of_le ac]; exact left_mem_Icc.mpr ac)
    rw [uIcc_of_le ac] at cc
    exact cc.congr ft
  · intro t ht; rw [left a ab,L.l,zero_add,ft t ht]
  · rw [show angular m (join b u w) = join b (angular m u) (angular m w) by
      funext t; by_cases h : t ≤ b <;> simp [angular,join,h]]
    exact (joinInt ab bc L.ang R.ang).1
  · rw [show density m x (join b u w) (join b v p) =
        join b (density m x u v) (density m x w p) by
      funext t; by_cases h : t ≤ b <;> simp [density,angular,join,h]]
    exact (joinInt ab bc (L.int ab x) (R.int bc x)).2

def Patch (m : ℕ) (x a b : ℝ) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Fintype.card I = n)
    (U V : (I → ℝ) →ₗ[ℝ] ℝ → ℝ), ∀ z, Piece m a b (U z) (V z) ∧
      (z ≠ 0 → (∫ t in a..b, density m x (U z) (V z) t) < 0)

def combine {I J : Type} (b : ℝ) (U : (I → ℝ) →ₗ[ℝ] ℝ → ℝ)
    (V : (J → ℝ) →ₗ[ℝ] ℝ → ℝ) : (I ⊕ J → ℝ) →ₗ[ℝ] ℝ → ℝ where
  toFun z := join b (U (z ∘ Sum.inl)) (V (z ∘ Sum.inr))
  map_add' z w := by
    funext t
    have e {K : Type} (f : K → I ⊕ J) : (z+w) ∘ f = z ∘ f + w ∘ f := rfl
    by_cases h : t ≤ b <;> simp [join,h,e]
  map_smul' a z := by
    funext t
    have e {K : Type} (f : K → I ⊕ J) : (a • z) ∘ f = a • (z ∘ f) := rfl
    by_cases h : t ≤ b <;> simp [join,h,e]

theorem Patch.add {k : ℕ} (L : Patch m x a b n) (R : Patch m x b c k)
    (ab : a ≤ b) (bc : b ≤ c) : Patch m x a c (n+k) := by
  obtain ⟨I,fi,ci,U,V,l⟩ := L
  obtain ⟨J,fj,cj,W,P,r⟩ := R
  refine ⟨I ⊕ J,inferInstance,by simp [ci,cj],combine b U W,combine b V P,?_⟩
  intro z
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  obtain ⟨A,B⟩ := l u
  obtain ⟨D,E⟩ := r v
  obtain ⟨piece,eq⟩ := appendPiece x ab bc A D
  refine ⟨piece,fun nz => eq.trans_lt ?_⟩
  by_cases hu : u = 0
  · have ne : v ≠ 0 := fun hv => nz (by
      funext i; cases i with
      | inl i => exact congrFun hu i
      | inr i => exact congrFun hv i)
    simpa [hu,density,angular] using E ne
  by_cases hv : v = 0
  · simpa [hv,density,angular] using B hu
  exact add_neg (B hu) (E hv)

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.Patch.add
