import FiveDecode

namespace Seven.Gap
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- One unbounded variable. Computes no block LCM. The last test prevents
a non-reduced input from masquerading as the recovered denominator. -/
def hit (q : Nat) : Bool :=
  let (n,m) := decode q
  decide (n+7 ≤ m ∧ D (m%60) 7 = 5*D (n%60) 7 ∧
    P m 7 = 5*P n 7 ∧ denominator n m = q)

theorem hit_iff (q : Nat) :
    hit q = true ↔ ∃ n m, Five n m ∧ denominator n m = q := by
  constructor
  · intro h
    unfold hit at h
    generalize decode q = z at h
    obtain ⟨n,m⟩ := z
    simp only [decide_eq_true_eq] at h
    obtain ⟨hd,hr,hp,hq⟩ := h
    refine ⟨n,m,⟨hd,(exact_equation n m).mpr ?_,hr⟩,hq⟩
    rw [hp, hr, Nat.mul_comm 5 (P n 7), Nat.mul_assoc]
  · rintro ⟨n,m,h,rfl⟩
    have he := (exact_equation n m).mp h.collision
    rw [h.ratio, ← Nat.mul_assoc, Nat.mul_comm (P n 7) 5] at he
    have hpos : 0 < D (n%60) 7 := by
      have d := (residue_table ⟨n%60,by omega⟩).2
      change D (n%60) 7 ∣ 720 at d
      apply Classical.byContradiction
      intro h0
      rw [show D (n%60) 7 = 0 by omega] at d
      exact (by decide : ¬ 0 ∣ (720:Nat)) d
    have hp := Nat.eq_of_mul_eq_mul_right hpos he
    unfold hit
    rw [(reconstruction h).1]
    simp only [decide_eq_true_eq]
    exact ⟨h.disjoint,h.ratio,hp,True.intro⟩

/-- Exact remaining obligation for this ratio. -/
theorem ratio_five_iff :
    (∀ n m, n+7 ≤ m → D (m%60) 7 = 5*D (n%60) 7 → M m 7 ≠ M n 7) ↔
      ∀ q, hit q = false := by
  constructor
  · intro hall q
    cases eq : hit q with
    | false => rfl
    | true =>
      obtain ⟨n,m,h,_⟩ := (hit_iff q).mp eq
      exact False.elim (hall n m h.disjoint h.ratio h.collision)
  · intro h n m hd hr he
    have hh := (hit_iff (denominator n m)).mpr ⟨n,m,⟨hd,he,hr⟩,rfl⟩
    rw [h] at hh
    contradiction

/-- A modular obstruction along the recovered scale, valid for every hit. -/
theorem scale_divides {q : Nat} (h : hit q = true) :
    (scale q : Int) ∣ 900*A q (numerator q) 2 := by
  obtain ⟨n,m,c,rfl⟩ := (hit_iff q).mp h
  let g : Int := common n m
  let u := Z (X n)/g
  let v := Z (X m)/g
  have ha := (extract c).1
  have hg : 0 < g := by
    have := ha.large
    have hp := Int.gcd_pos_of_ne_zero_left (Z (X m)) (by omega : Z (X n) ≠ 0)
    unfold g common
    omega
  have he : g*u = Z (X n) := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left ..)
  have hf : g*v = Z (X m) := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_right ..)
  have hb : Point (g*u) (g*v) := by rw [he,hf]; exact ha
  have hu : 0 ≤ u := Int.ediv_nonneg (by have := ha.large; omega) (by omega)
  have hr := relation hb
  obtain ⟨hp,hs⟩ := recover hg hb
  change (scale u.toNat:Int) ∣ 900*A u.toNat (numerator u.toNat) 2
  rw [hs,hp,Int.toNat_of_nonneg hu]
  refine ⟨42*g^2*A u v 5 + 44*g*A u v 4 - 465*A u v 3 - g^4*A u v 7, ?_⟩
  apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by omega : g ≠ 0) (m:=2))
  unfold A at hr ⊢
  grind

theorem test_controls :
    root 0 1 7 = 0 ∧ root 127 1 7 = 1 ∧ root 128 1 7 = 2 ∧
    root 129 1 7 = 2 ∧ root 35 4 2 = 2 ∧ root 36 4 2 = 3 ∧
    numerator 12 = 19 ∧ scale 12 = 10 ∧ decode 12 = (7,9) ∧
    numerator 140 = 221 ∧ scale 140 = 1 ∧ decode 140 = (8,11) ∧
    denominator 8 11 = 140 ∧ hit 140 = false ∧ hit 0 = false ∧
    D 23 7 = 5*D 5 7 ∧ common 5 23 = 1 ∧ M 23 7 ≠ M 5 7 ∧
    M 4 3 = M 13 2 ∧ M 3 4 = M 19 2 ∧
    F 2 = 5*F 1 ∧ eval terms 1 2 ≠ 0 ∧ eval terms 2 1 = 0 := by decide +kernel

#print axioms hit_iff
#print axioms ratio_five_iff
#print axioms scale_divides
#print axioms test_controls
end Seven.Gap
