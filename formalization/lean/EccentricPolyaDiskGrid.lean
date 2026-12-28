import EccentricPolyaRadialCell
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot
set_option maxHeartbeats 3000000
variable {m n : ℕ} {x a b : ℝ}

variable {c δ : ℝ} {k N : ℕ}

def Pins (x : ℝ) (m : ℕ) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Fintype.card ι = n) (T : ι → ℝ),
    ∀ u v, Radial u v → IntervalIntegrable (angular m u) volume 0 1 →
      (∀ i, u (T i) = 0) → 0 ≤ ∫ s in a..b, density m x u v s

theorem Pins.join (left : Pins x m a b n) (right : Pins x m b c k)
    (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (hc : c ≤ 1) : Pins x m a c (n+k) := by
  obtain ⟨I,fi,ci,T,h⟩ := left
  obtain ⟨J,fj,cj,S,g⟩ := right
  refine ⟨I ⊕ J,inferInstance,by simp [ci,cj],Sum.elim T S,?_⟩
  intro u v w i pin
  have ii := densityInt (x:=x) w i
  rw [← integral_add_adjacent_intervals (subdisk ii ha ab (bc.trans hc))
    (subdisk ii (ha.trans ab) bc hc)]
  exact add_nonneg (h u v w i (fun j => pin (.inl j))) (g u v w i (fun j => pin (.inr j)))

theorem Pins.cap (w : Pins x m 0 1 n) : modes m x ≤ n := by
  unfold modes
  apply csSup_le'
  rintro k ⟨U,V,h⟩
  obtain ⟨I,fi,ci,T,g⟩ := w
  by_contra! big
  let P : (Fin k → ℝ) →ₗ[ℝ] I → ℝ := {
    toFun z j := mix z U (T j)
    map_add' := by intros; funext; simp [mix,add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [mix,Finset.mul_sum,mul_assoc] }
  obtain ⟨z,nz,e⟩ := Analytic.escape P (by simp only [Module.finrank_pi,Fintype.card_fin,ci]; exact big)
  obtain ⟨r,i,lt⟩ := h z
  specialize lt nz
  rw [evalAction r i] at lt
  exact lt.not_ge (g _ _ r i (fun j => congrFun e j))

theorem innerPin (xp : 0 ≤ x) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1)
    (small : x*(b-a) ≤ 1) (m : ℕ) : Pins x m a b 1 := by
  refine ⟨Unit,inferInstance,by simp,fun _ => b,?_⟩
  intro u v h i pin
  have kin := subdisk h.kinetic ha ab.le hb
  have ang := subdisk i ha ab.le hb
  have ms := subdisk h.mass ha ab.le hb
  have k : 0 ≤ ∫ s in a..b, s*v s^2 :=
    intervalIntegral.integral_nonneg ab.le (fun s hs => mul_nonneg (ha.trans hs.1) (sq_nonneg _))
  have j : 0 ≤ ∫ s in a..b, angular m u s :=
    intervalIntegral.integral_nonneg ab.le (fun s hs =>
      div_nonneg (by positivity) (ha.trans hs.1))
  have p : (x*(b-a))^2 ≤ 1 := pow_le_one₀ (mul_nonneg xp (sub_nonneg.mpr ab.le)) small
  unfold density
  rw [intervalIntegral.integral_sub (kin.add ang) (ms.const_mul _),
    intervalIntegral.integral_add kin ang,intervalIntegral.integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_right p k,j,
    mul_le_mul_of_nonneg_left (radialPin h ha ab hb (pin ())) (sq_nonneg x)]

def leftEdge (δ : ℝ) (j : ℕ) := (j+1:ℝ)*δ

theorem radialCap (xp : 0 ≤ x) (dp : 0 < δ) (np : 0 < N)
    (sm : x*δ ≤ N) (endp : leftEdge δ k = 1) (m : ℕ) :
    modes m x ≤ N + ∑ j ∈ Finset.range k, toll x (leftEdge δ j) (leftEdge δ j+δ) m := by
  have fin : δ ≤ 1 := by
    unfold leftEdge at endp
    linarith [show 0 ≤ (k:ℝ)*δ by positivity]
  let e := δ/N
  have ep : 0 < e := by unfold e; positivity
  have ne : (N:ℝ)*e = δ := mul_div_cancel₀ _ (by positivity)
  have first (i : ℕ) (hi : i ≤ N) : Pins x m 0 (i*e) i := by
    induction i with
    | zero => exact ⟨Empty,inferInstance,by simp,fun _ => 0,by simp⟩
    | succ i ih =>
      have step : (i:ℝ)*e < (i+1:ℕ)*e := by push_cast; linarith
      have h : (i+1:ℕ)*e ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : ((i+1:ℕ):ℝ) ≤ N) ep.le).trans
          (ne.le.trans fin)
      have sc : x*e ≤ 1 := by
        unfold e
        rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
        exact sm
      exact (ih (by omega)).join (innerPin xp (by positivity) step h
        (by push_cast; linarith only [sc]) m) le_rfl (by positivity) step.le h
  have next (i : ℕ) (hi : i ≤ k) : Pins x m 0 (leftEdge δ i)
      (N + ∑ j ∈ Finset.range i, toll x (leftEdge δ j) (leftEdge δ j+δ) m) := by
    induction i with
    | zero => simpa [ne,leftEdge] using first N le_rfl
    | succ i ih =>
      let a := leftEdge δ i
      have ap : 0 < a := by unfold a leftEdge; positivity
      have step : leftEdge δ (i+1) = a+δ := by unfold a leftEdge; push_cast; ring
      have h : a+δ ≤ 1 := by
        rw [← step,← endp]
        exact mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast hi) _) dp.le
      have ab : a < a+δ := by linarith
      obtain ⟨T,w⟩ := shellPins ap ab h x m
      rw [step,Finset.sum_range_succ,← add_assoc]
      exact (ih (by omega)).join ⟨Fin _,inferInstance,Fintype.card_fin _,T,w⟩
        le_rfl ap.le ab.le h
  have w := next k le_rfl
  rw [endp] at w
  exact w.cap

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.radialCap
