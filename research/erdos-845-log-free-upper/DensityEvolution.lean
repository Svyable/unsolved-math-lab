import DensityStep
set_option autoImplicit false
set_option warningAsError true
namespace Erdos845Upper.Density

open Erdos845Upper.Peak Erdos845Upper.Ledger Erdos845Upper.Evolution

def activeSlope (m : Nat) (f : Nat→Nat) (i : Nat) : Int :=
  if (i+1)%m=0 then 0 else slopeSq f i

theorem activeSlope_nonneg (m : Nat) (f : Nat→Nat) (i : Nat) :
    0≤activeSlope m f i := by
  unfold activeSlope
  split
  · omega
  · exact Grid.sq_nonneg _

theorem block_active (m : Nat) (f : Nat→Nat) (hm : 0<m) (k : Nat) :
    sumAt (activeSlope m f) (k*m) m=sumAt (slopeSq f) (k*m) (m-1) := by
  have he : m-1+1=m := by omega
  have hs : sumAt (activeSlope m f) (k*m) m=
      sumAt (activeSlope m f) (k*m) (m-1)+activeSlope m f (k*m+(m-1)) := by
    calc
      _ = sumAt (activeSlope m f) (k*m) (m-1+1) :=
        congrArg (sumAt (activeSlope m f) (k*m)) he.symm
      _ = _ := rfl
  rw [hs]
  have hend : k*m+(m-1)+1=(k+1)*m := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hz : activeSlope m f (k*m+(m-1))=0 := by
    unfold activeSlope
    rw [hend,Nat.mul_mod_left]
    rfl
  rw [hz,Int.add_zero]
  apply sumAt_congr
  intro i hi
  unfold activeSlope
  have hn : k*m+i+1=k*m+(i+1) := by omega
  rw [hn,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (show i+1<m by omega)]
  simp

theorem avg_dup (m : Nat) (f g : Nat→Nat) (hm : 0<m)
    (h : Average m f g) (k : Nat) : cell g (2*k+1)=cell g (2*k) := by
  have ha := avg_even m f g h k
  have hb := avg_odd m f g h k
  have hc : (m:Int)*cell g (2*k+1)=(m:Int)*cell g (2*k) := hb.trans ha.symm
  have hp : 0<(m:Int) := by omega
  exact Int.le_antisymm (mul_cancel_le (m:Int) _ _ hp (by rw [hc]; exact Int.le_refl _))
    (mul_cancel_le (m:Int) _ _ hp (by rw [hc]; exact Int.le_refl _))

theorem sumAt_two (f : Nat→Int) (a : Nat) :
    sumAt f a 2=f a+f (a+1) := by simp [sumAt]

/-- Every active boundary up to an aligned cutoff is paid for, including
the cutoff itself (inactive). No per-step aggregate loss is assumed. -/
theorem aligned_loss (m : Nat) (f g : Nat→Nat) (hm : 0<m)
    (h : Average m f g) (hd : ∀ i j, i≤j→f j≤f i) (B : Nat) :
    sumAt (activeSlope m f) 0 (B*m)≤
      2*sumAt (sqCell f) 0 (B*m)-(m:Int)*sumAt (sqCell g) 0 (2*B) := by
  induction B with
  | zero => simp [sumAt]
  | succ B ih =>
    have hb := average_block_loss m f g hm h hd B
    rw [← block_active m f hm B] at hb
    have hdg : sqCell g (2*B+1)=sqCell g (2*B) := by
      unfold sqCell
      rw [avg_dup m f g hm h B]
    rw [show (B+1)*m=B*m+m by rw [Nat.add_mul,Nat.one_mul],
      show 2*(B+1)=2*B+2 by omega]
    rw [sumAt_add,sumAt_add,sumAt_add]
    simp only [Nat.zero_add,sumAt_two,hdg,Int.mul_add]
    -- The two identical new cells contribute twice the squared average.
    have hh : (m:Int)*sqCell g (2*B)+(m:Int)*sqCell g (2*B)=
        2*((m:Int)*sqCell g (2*B)) := by omega
    omega

theorem row_active_eq (r m : Nat) (f : Nat→Nat) (N : Nat) :
    Erdos845Upper.normB (row r (fun n=>if n%m=0 then 0 else jump f n) N)=
      sumAt (activeSlope m f) 0 N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (if (N+1)%m=0 then 0 else jump f (N+1))*
        (if (N+1)%m=0 then 0 else jump f (N+1))+
      Erdos845Upper.normB (row r (fun n=>if n%m=0 then 0 else jump f n) N)=
      sumAt (activeSlope m f) 0 N+activeSlope m f (0+N)
    rw [ih,Nat.zero_add]
    unfold activeSlope
    by_cases hz : (N+1)%m=0
    · simp [hz]
    · simp only [hz,if_false,jump,slopeSq,cell]
      omega

/-- Add the physical widths and common energy scale. This is the exact
local loss law at an arbitrary index prefix, derived from aligned blocks. -/
theorem physical_loss (m w v D B N r : Nat) (f g : Nat→Nat) (E F : Int)
    (hm : 0<m) (hD : 0<D) (hfloor : D≤w) (hmesh : 2*v=m*w)
    (h : Average m f g) (hd : ∀ i j, i≤j→f j≤f i)
    (hN : N≤B*m)
    (hE : (D:Int)*E=(w:Int)*sumAt (sqCell f) 0 (B*m))
    (hF : (D:Int)*F=(v:Int)*sumAt (sqCell g) 0 (2*B)) :
    Erdos845Upper.normB (row r (fun n=>if n%m=0 then 0 else jump f n) N)
      ≤2*(E-F) := by
  rw [row_active_eq]
  have hp := sumAt_prefix_le (activeSlope m f) 0 N (B*m) hN (activeSlope_nonneg m f)
  have hn := sumAt_nonneg (activeSlope m f) 0 N (fun i _=>activeSlope_nonneg m f _)
  have hh := aligned_loss m f g hm h hd B
  have hs := Int.mul_le_mul_of_nonneg_left (Int.le_trans hp hh) (Int.natCast_nonneg w)
  have hf : (D:Int)≤(w:Int) := Int.ofNat_le.mpr hfloor
  have hdw := Int.mul_le_mul_of_nonneg_right hf hn
  have hm' : 2*(v:Int)=(m:Int)*(w:Int) := by
    have hi := congrArg (fun n : Nat=>(n:Int)) hmesh
    simp only [Int.natCast_mul] at hi
    exact hi
  have heq : (w:Int)*(2*sumAt (sqCell f) 0 (B*m)-
      (m:Int)*sumAt (sqCell g) 0 (2*B))=(D:Int)*(2*(E-F)) := by
    calc
      _ = 2*((w:Int)*sumAt (sqCell f) 0 (B*m))-
          ((m:Int)*(w:Int))*sumAt (sqCell g) 0 (2*B) := by
        generalize sumAt (sqCell f) 0 (B*m)=A
        generalize sumAt (sqCell g) 0 (2*B)=C
        grind only
      _ = 2*((w:Int)*sumAt (sqCell f) 0 (B*m))-
          2*((v:Int)*sumAt (sqCell g) 0 (2*B)) := by rw [← hm',Int.mul_assoc]
      _ = _ := by rw [← hE,← hF]; grind only
  rw [heq] at hs
  exact mul_cancel_le (D:Int) _ _ (by omega) (Int.le_trans hdw hs)

theorem prefixMass_eq (f : Nat→Nat) (n : Nat) :
    sumAt (cell f) 0 n=(prefixMass f n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumAt,prefixMass,ih,cell,Nat.zero_add,Int.natCast_add]

theorem sumAt_zero (f : Nat→Int) (a k : Nat) (h : ∀ i, a≤i→f i=0) :
    sumAt f a k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumAt,ih,h (a+k) (by omega),Int.add_zero]

theorem support_sum (f : Nat→Int) (a b : Nat) (hab : a≤b)
    (h : ∀ i, a≤i→f i=0) : sumAt f 0 b=sumAt f 0 a := by
  have he : b=a+(b-a) := by omega
  conv => lhs; rw [he,sumAt_add]
  rw [Nat.zero_add,sumAt_zero f a (b-a) h,Int.add_zero]

theorem support_prefix (f : Nat→Int) (a n : Nat)
    (hn : ∀ i, 0≤f i) (hz : ∀ i, a≤i→f i=0) :
    sumAt f 0 n≤sumAt f 0 a := by
  by_cases h : n≤a
  · exact sumAt_prefix_le f 0 n a h hn
  · rw [support_sum f a n (by omega) hz]
    exact Int.le_refl _

theorem cell_nonneg (f : Nat→Nat) (i : Nat) : 0≤cell f i :=
  Int.natCast_nonneg _

theorem sqCell_nonneg (f : Nat→Nat) (i : Nat) : 0≤sqCell f i :=
  Grid.sq_nonneg _

theorem cell_zero (f : Nat→Nat) (a : Nat) (hz : ∀ i, a≤i→f i=0) :
    ∀ i, a≤i→cell f i=0 := by
  intro i hi
  simp [cell,hz i hi]

theorem sqCell_zero (f : Nat→Nat) (a : Nat) (hz : ∀ i, a≤i→f i=0) :
    ∀ i, a≤i→sqCell f i=0 := by
  intro i hi
  simp [sqCell,cell,hz i hi]

theorem physical_mass (m w v B : Nat) (f g : Nat→Nat)
    (hmesh : 2*v=m*w) (h : Average m f g) :
    (v:Int)*sumAt (cell g) 0 (2*B)=(w:Int)*sumAt (cell f) 0 (B*m) := by
  have hmass := average_mass m f g h B
  have hm : 2*(v:Int)=(m:Int)*(w:Int) := by
    have hi := congrArg (fun n : Nat=>(n:Int)) hmesh
    simp only [Int.natCast_mul] at hi
    exact hi
  have he : 2*((v:Int)*sumAt (cell g) 0 (2*B))=
      2*((w:Int)*sumAt (cell f) 0 (B*m)) := by
    calc
      _ = (2*(v:Int))*sumAt (cell g) 0 (2*B) := by rw [Int.mul_assoc]
      _ = (w:Int)*((m:Int)*sumAt (cell g) 0 (2*B)) := by rw [hm]; ac_rfl
      _ = (w:Int)*(2*sumAt (cell f) 0 (B*m)) := by rw [hmass]
      _ = _ := by ac_rfl
  omega

/-- The finite-support history needs only actual averages, mesh laws, initial
mass/descending order, and the exact physical energy definition. -/
structure AveragedHistory where
  L : Nat
  D : Nat
  Q : Nat
  m : Nat→Nat
  w : Nat→Nat
  f : Nat→Nat→Nat
  cap : Nat→Nat
  E : Nat→Int
  positiveD : 0<D
  odd : ∀ t<L, m t%2=1
  mesh : ∀ t<L, 2*w (t+1)=m t*w t
  lower : ∀ t≤L, D≤w t
  initialDown : ∀ i j, i≤j→f 0 j≤f 0 i
  initialMass : (w 0:Int)*sumAt (cell (f 0)) 0 (cap 0)≤(D:Int)*(Q:Int)
  average : ∀ t<L, Average (m t) (f t) (f (t+1))
  support : ∀ t≤L, ∀ i, cap t≤i→f t i=0
  energyEq : ∀ t≤L, (D:Int)*E t=(w t:Int)*sumAt (sqCell (f t)) 0 (cap t)

theorem history_pos (P : AveragedHistory) (t : Nat) (ht : t<P.L) : 0<P.m t := by
  have hh := P.odd t ht
  by_cases hz : P.m t=0
  · simp [hz] at hh
  · exact Nat.pos_of_ne_zero hz

theorem history_down (P : AveragedHistory) (t : Nat) (ht : t≤P.L) :
    ∀ i j, i≤j→P.f t j≤P.f t i := by
  induction t with
  | zero => exact P.initialDown
  | succ t ih =>
    exact average_down _ _ _ (history_pos P t (by omega))
      (P.average t (by omega)) (ih (by omega))

theorem history_peak (P : AveragedHistory) (s t : Nat) (hst : s≤t) (ht : t≤P.L) :
    P.f t 0≤P.f s 0 := by
  induction t with
  | zero =>
    have he : s=0 := by omega
    subst s
    exact Nat.le_refl _
  | succ t ih =>
    by_cases he : s=t+1
    · rw [he]
      exact Nat.le_refl _
    · have hprev := ih (by omega) (by omega)
      have hh := average_peak _ _ _ (history_pos P t (by omega))
        (P.average t (by omega)) (history_down P t (by omega))
      exact Nat.le_trans hh hprev

theorem full_mass_step (P : AveragedHistory) (t : Nat) (ht : t<P.L) :
    (P.w (t+1):Int)*sumAt (cell (P.f (t+1))) 0 (P.cap (t+1))=
      (P.w t:Int)*sumAt (cell (P.f t)) 0 (P.cap t) := by
  let B := P.cap t+P.cap (t+1)+1
  have hm := history_pos P t ht
  have hB : B≤B*P.m t := by
    have hh := Nat.mul_le_mul_left B (show 1≤P.m t by omega)
    simpa only [Nat.mul_one] using hh
  have h1 : P.cap t≤B*P.m t := by
    dsimp [B] at hB
    dsimp [B]
    omega
  have h2 : P.cap (t+1)≤2*B := by dsimp [B]; omega
  have hh := physical_mass (P.m t) (P.w t) (P.w (t+1)) B (P.f t) (P.f (t+1))
    (P.mesh t ht) (P.average t ht)
  rw [support_sum _ _ _ h1 (cell_zero _ _ (P.support t (by omega))),
      support_sum _ _ _ h2 (cell_zero _ _ (P.support (t+1) (by omega)))] at hh
  exact hh

theorem history_full_mass (P : AveragedHistory) (t : Nat) (ht : t≤P.L) :
    (P.w t:Int)*sumAt (cell (P.f t)) 0 (P.cap t)≤(P.D:Int)*(P.Q:Int) := by
  induction t with
  | zero => exact P.initialMass
  | succ t ih =>
    rw [full_mass_step P t (by omega)]
    exact ih (by omega)

theorem history_mass (P : AveragedHistory) (t : Nat) (ht : t≤P.L) (n : Nat) :
    P.w t*prefixMass (P.f t) n≤P.D*P.Q := by
  have hb := support_prefix (cell (P.f t)) (P.cap t) n
    (cell_nonneg _) (cell_zero _ _ (P.support t ht))
  have hh := Int.mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg (P.w t))
  have hc := Int.le_trans hh (history_full_mass P t ht)
  rw [prefixMass_eq] at hc
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul] using hc)

theorem history_energy (P : AveragedHistory) (t : Nat) (ht : t≤P.L) :
    0≤P.E t ∧ P.E t≤(P.Q:Int)*(P.f t 0:Int) := by
  have hnon := sumAt_nonneg (sqCell (P.f t)) 0 (P.cap t)
    (fun i _=>sqCell_nonneg _ _)
  have hE := P.energyEq t ht
  have hn := Int.mul_nonneg (Int.natCast_nonneg (P.w t)) hnon
  have hn' : (P.D:Int)*0≤(P.D:Int)*P.E t := by
    rw [hE,Int.mul_zero]
    exact hn
  constructor
  · exact mul_cancel_le _ _ _ (by have h := P.positiveD; omega) hn'
  · have hb := sumAt_mono (sqCell (P.f t))
      (fun i=>cell (P.f t) 0*cell (P.f t) i) 0 (P.cap t) (by
        intro i _
        have hh := history_down P t ht 0 (0+i) (by omega)
        exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hh) (cell_nonneg _ _))
    rw [sumAt_scale] at hb
    have hmul := Int.mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg (P.w t))
    have hm := Int.mul_le_mul_of_nonneg_left (history_full_mass P t ht)
      (cell_nonneg (P.f t) 0)
    have hc : (P.D:Int)*P.E t≤(P.D:Int)*((P.Q:Int)*(P.f t 0:Int)) := by
      calc
        _ = _ := hE
        _ ≤ _ := hmul
        _ = cell (P.f t) 0*((P.w t:Int)*sumAt (cell (P.f t)) 0 (P.cap t)) := by ac_rfl
        _ ≤ _ := hm
        _ = _ := by change (P.f t 0:Int)*((P.D:Int)*(P.Q:Int))=_; ac_rfl
    exact mul_cancel_le _ _ _ (by have h := P.positiveD; omega) hc

theorem history_loss (P : AveragedHistory) (t : Nat) (ht : t<P.L) (r N : Nat) :
    Erdos845Upper.normB (row r (fun n=>if n%P.m t=0 then 0 else jump (P.f t) n) N)≤
      2*(P.E t-P.E (t+1)) := by
  let B := P.cap t+P.cap (t+1)+N+1
  have hm := history_pos P t ht
  have hB : B≤B*P.m t := by
    have hh := Nat.mul_le_mul_left B (show 1≤P.m t by omega)
    simpa only [Nat.mul_one] using hh
  have h1 : P.cap t≤B*P.m t := by
    have hh : P.cap t≤B := by dsimp [B]; omega
    exact Nat.le_trans hh hB
  have h2 : P.cap (t+1)≤2*B := by dsimp [B]; omega
  have hN : N≤B*P.m t := by
    have hh : N≤B := by dsimp [B]; omega
    exact Nat.le_trans hh hB
  have hE := P.energyEq t (by omega)
  have hF := P.energyEq (t+1) (by omega)
  have he := support_sum _ _ _ h1 (sqCell_zero _ _ (P.support t (by omega)))
  have hf := support_sum _ _ _ h2 (sqCell_zero _ _ (P.support (t+1) (by omega)))
  rw [← he] at hE
  rw [← hf] at hF
  exact physical_loss (P.m t) (P.w t) (P.w (t+1)) P.D B N r
    (P.f t) (P.f (t+1)) (P.E t) (P.E (t+1)) hm P.positiveD
    (P.lower t (by omega)) (P.mesh t ht) (P.average t ht)
    (history_down P t (by omega)) hN hE hF

def toEvolution (P : AveragedHistory) : LocalEvolution where
  L := P.L
  D := P.D
  Q := P.Q
  m := P.m
  w := P.w
  f := P.f
  E := P.E
  positiveD := P.positiveD
  odd := P.odd
  mesh := P.mesh
  lower := P.lower
  down := history_down P
  mass := history_mass P
  peakMono := history_peak P
  energy := history_energy P
  persist := fun t ht n hn=>average_persist _ _ _ (history_pos P t ht)
    (P.average t ht) (history_down P t (by omega)) n hn
  loss := history_loss P

/-- No local energy, persistence, or mass monotonicity postulates remain. -/
theorem averaged_history_decay (P : AveragedHistory) :
    (P.L+1)*(P.f P.L 0*P.f P.L 0)≤3456*(P.Q*P.Q) :=
  local_evolution_decay (toEvolution P)

#print axioms block_active
#print axioms aligned_loss
#print axioms row_active_eq
#print axioms physical_loss
#print axioms physical_mass
#print axioms history_down
#print axioms history_peak
#print axioms history_mass
#print axioms history_energy
#print axioms history_loss
#print axioms averaged_history_decay

end Erdos845Upper.Density
