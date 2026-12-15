import DensityEvolution

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Multiplicity

open Erdos845Upper.Density Erdos845Upper.Peak
open Erdos845Upper.Trace Erdos845Upper.Routing

/-- Ordinary nonnegative integer cell counts. -/
def natSumAt (f : Nat→Nat) (a : Nat) : Nat→Nat
  | 0 => 0
  | k+1 => natSumAt f a k+f (a+k)

theorem natSumAt_cast (f : Nat→Nat) (a k : Nat) :
    (natSumAt f a k:Int)=sumAt (cell f) a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [natSumAt,sumAt,Int.natCast_add,ih,cell]

theorem natSumAt_zero (f : Nat→Nat) (a k : Nat)
    (h : ∀ i, a≤i→f i=0) : natSumAt f a k=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [natSumAt,ih,h (a+k) (by omega),Nat.add_zero]

/-- Zero-based reverse threshold multiplicity recurrence. Every old cell
contributes once to each of two cells in its quotient block. -/
def counts (m : Nat→Nat) : Nat→Nat→Nat
  | 0,i => if i=0 then 1 else 0
  | t+1,i => natSumAt (counts m t) ((i/2)*m t) (m t)

theorem counts_support (m : Nat→Nat) (L t : Nat)
    (hm : ∀ u<L, 0<m u) (ht : t≤L) (i : Nat) (hi : 2^t≤i) :
    counts m t i=0 := by
  induction t generalizing i with
  | zero =>
    have hne : i≠0 := by simp only [Nat.pow_zero] at hi; omega
    simp [counts,hne]
  | succ t ih =>
    rw [Nat.pow_succ] at hi
    have hq : 2^t≤i/2 := by omega
    have hmul : i/2≤(i/2)*m t := by
      have hh := Nat.mul_le_mul_left (i/2) (show 1≤m t by
        have := hm t (by omega); omega)
      simpa only [Nat.mul_one] using hh
    unfold counts
    apply natSumAt_zero
    intro j hj
    exact ih (by omega) j (by omega)

def scale (m : Nat→Nat) (L t : Nat) : Nat :=
  factors (segment m t (L-t))

theorem scale_end (m : Nat→Nat) (L : Nat) : scale m L L=1 := by
  simp [scale,segment,factors]

theorem scale_step (m : Nat→Nat) (L t : Nat) (ht : t<L) :
    scale m L t=m t*scale m L (t+1) := by
  unfold scale
  rw [show L-t=(L-(t+1))+1 by omega]
  rfl

theorem scale_pos (m : Nat→Nat) (L t : Nat) (ho : ∀ u<L, m u%2=1)
    (ht : t≤L) : 0<scale m L t := by
  have hh : ∀ a∈segment m t (L-t), a%2=1 := by
    intro a ha
    obtain ⟨u,_,hu,he⟩ := segment_mem m t (L-t) a ha
    rw [he]
    exact ho u (by omega)
  have hodd := factors_odd (segment m t (L-t)) hh
  change scale m L t%2=1 at hodd
  by_cases hz : scale m L t=0
  · simp [hz] at hodd
  · exact Nat.pos_of_ne_zero hz

/-- The product of remaining multipliers clears all averaging divisions.
The extra D clears the energy denominator. -/
def height (m : Nat→Nat) (L D t i : Nat) : Nat :=
  D*scale m L t*counts m t i

def exactEnergy (m w : Nat→Nat) (L D t : Nat) : Int :=
  (w t:Int)*(D:Int)*(scale m L t:Int)*(scale m L t:Int)*
    sumAt (sqCell (counts m t)) 0 (2^t)

theorem height_cell (m : Nat→Nat) (L D t i : Nat) :
    cell (height m L D t) i=(D:Int)*(scale m L t:Int)*cell (counts m t) i := by
  simp only [cell,height,Int.natCast_mul]

theorem height_average (m : Nat→Nat) (L D t : Nat) (ht : t<L) :
    Average (m t) (height m L D t) (height m L D (t+1)) := by
  intro i
  have hs := scale_step m L t ht
  have hc : cell (counts m (t+1)) i=
      sumAt (cell (counts m t)) ((i/2)*m t) (m t) := by
    change (natSumAt (counts m t) ((i/2)*m t) (m t):Int)=_
    exact natSumAt_cast _ _ _
  rw [height_cell,hc]
  unfold blockSum
  have hsum : sumAt (cell (height m L D t)) (i/2*m t) (m t)=
      ((D:Int)*(scale m L t:Int))*
        sumAt (cell (counts m t)) (i/2*m t) (m t) := by
    rw [← sumAt_scale]
    apply sumAt_congr
    intro j _
    exact height_cell m L D t _
  rw [hsum,hs,Int.natCast_mul]
  ac_rfl

theorem height_energy (m w : Nat→Nat) (L D t : Nat) :
    (D:Int)*exactEnergy m w L D t=
      (w t:Int)*sumAt (sqCell (height m L D t)) 0 (2^t) := by
  let C : Int := (D:Int)*(scale m L t:Int)
  have hsum : sumAt (sqCell (height m L D t)) 0 (2^t)=
      (C*C)*sumAt (sqCell (counts m t)) 0 (2^t) := by
    rw [← sumAt_scale]
    apply sumAt_congr
    intro j _
    unfold sqCell
    simp only [height_cell]
    change (C*cell (counts m t) (0+j))*(C*cell (counts m t) (0+j))=_
    ac_rfl
  rw [hsum]
  unfold exactEnergy
  dsimp [C]
  ac_rfl

structure MeshSchedule where
  L : Nat
  D : Nat
  m : Nat→Nat
  w : Nat→Nat
  positiveD : 0<D
  odd : ∀ t<L, m t%2=1
  mesh : ∀ t<L, 2*w (t+1)=m t*w t
  lower : ∀ t≤L, D≤w t

theorem mesh_multiplier_pos (P : MeshSchedule) (t : Nat) (ht : t<P.L) : 0<P.m t := by
  have h := P.odd t ht
  by_cases hz : P.m t=0
  · simp [hz] at h
  · exact Nat.pos_of_ne_zero hz

/-- A fully constructed finite-support exact average history. No averaging,
support, energy or initial distribution field is supplied by a caller. -/
def actualHistory (P : MeshSchedule) : AveragedHistory where
  L := P.L
  D := P.D
  Q := P.w 0*scale P.m P.L 0
  m := P.m
  w := P.w
  f := height P.m P.L P.D
  cap := fun t=>2^t
  E := exactEnergy P.m P.w P.L P.D
  positiveD := P.positiveD
  odd := P.odd
  mesh := P.mesh
  lower := P.lower
  initialDown := by
    intro i j hij
    by_cases h : j=0
    · have hi : i=0 := by omega
      simpa only [hi,h] using Nat.le_refl (height P.m P.L P.D 0 0)
    · simp [height,counts,h]
  initialMass := by
    change (P.w 0:Int)*sumAt (cell (height P.m P.L P.D 0)) 0 1≤
      (P.D:Int)*((P.w 0*scale P.m P.L 0:Nat):Int)
    have hh : sumAt (cell (height P.m P.L P.D 0)) 0 1=
        (P.D:Int)*(scale P.m P.L 0:Int) := by
      simp [sumAt,cell,height,counts]
    rw [hh,Int.natCast_mul]
    have he : (P.w 0:Int)*((P.D:Int)*(scale P.m P.L 0:Int))=
        (P.D:Int)*((P.w 0:Int)*(scale P.m P.L 0:Int)) := by ac_rfl
    rw [he]
    exact Int.le_refl _
  average := fun t ht=>height_average P.m P.L P.D t ht
  support := by
    intro t ht i hi
    unfold height
    rw [counts_support P.m P.L t (mesh_multiplier_pos P) ht i hi,Nat.mul_zero]
  energyEq := fun t _=>height_energy P.m P.w P.L P.D t

theorem terminal_mesh (P : MeshSchedule) :
    2^P.L*P.w P.L=P.w 0*scale P.m P.L 0 := by
  have h : ∀ t : Nat, t≤P.L →
      2^t*P.w t*scale P.m P.L t=P.w 0*scale P.m P.L 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.pow_zero,Nat.one_mul]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      rw [Nat.pow_succ]
      calc
        2^t*2*P.w (t+1)*scale P.m P.L (t+1) =
            2^t*(2*P.w (t+1))*scale P.m P.L (t+1) := by ac_rfl
        _ = 2^t*(P.m t*P.w t)*scale P.m P.L (t+1) := by
          rw [P.mesh t (by omega)]
        _ = 2^t*P.w t*(P.m t*scale P.m P.L (t+1)) := by ac_rfl
        _ = 2^t*P.w t*scale P.m P.L t := by
          rw [scale_step P.m P.L t (by omega)]
        _ = P.w 0*scale P.m P.L 0 := hprev
  simpa only [scale_end,Nat.mul_one] using h P.L (Nat.le_refl _)

/-- Concrete reverse multiplicity peak estimate: only the mesh schedule
is input. Every height and its energy have been defined and derived. -/
theorem reverse_peak (P : MeshSchedule) :
    (P.L+1)*((P.D*counts P.m P.L 0)*(P.D*counts P.m P.L 0))≤
      3456*((2^P.L*P.w P.L)*(2^P.L*P.w P.L)) := by
  have h := averaged_history_decay (actualHistory P)
  change (P.L+1)*(height P.m P.L P.D P.L 0*height P.m P.L P.D P.L 0)≤
    3456*((P.w 0*scale P.m P.L 0)*(P.w 0*scale P.m P.L 0)) at h
  simp only [height,scale_end,Nat.mul_one] at h
  rw [← terminal_mesh P] at h
  exact h

theorem terminal_counts_down (P : MeshSchedule) (i j : Nat) (hij : i≤j) :
    counts P.m P.L j≤counts P.m P.L i := by
  have h := history_down (actualHistory P) P.L (by change P.L≤P.L; omega) i j hij
  change height P.m P.L P.D P.L j≤height P.m P.L P.D P.L i at h
  simp only [height,scale_end,Nat.mul_one] at h
  exact Nat.le_of_mul_le_mul_left h P.positiveD

theorem prefix_counts_le (P : MeshSchedule) (n : Nat) :
    natSumAt (counts P.m P.L) 0 n≤n*counts P.m P.L 0 := by
  induction n with
  | zero => simp [natSumAt]
  | succ n ih =>
    have h := terminal_counts_down P 0 n (by omega)
    simp only [natSumAt,Nat.zero_add,Nat.add_mul,Nat.one_mul]
    omega

/-- Exact integer small-ball estimate for the first n reverse cells.
Divide by D²(2^L)² to obtain the probability form. -/
theorem reverse_small_ball (P : MeshSchedule) (n : Nat) :
    (P.L+1)*((P.D*natSumAt (counts P.m P.L) 0 n)*
      (P.D*natSumAt (counts P.m P.L) 0 n))≤
      3456*((n*2^P.L*P.w P.L)*(n*2^P.L*P.w P.L)) := by
  have h := prefix_counts_le P n
  have hh := Nat.mul_le_mul_left P.D h
  have hsq := Nat.mul_self_le_mul_self hh
  have hb := reverse_peak P
  calc
    _ ≤ (P.L+1)*((P.D*(n*counts P.m P.L 0))*
        (P.D*(n*counts P.m P.L 0))) := Nat.mul_le_mul_left _ hsq
    _ = (n*n)*((P.L+1)*((P.D*counts P.m P.L 0)*(P.D*counts P.m P.L 0))) := by ac_rfl
    _ ≤ (n*n)*(3456*((2^P.L*P.w P.L)*(2^P.L*P.w P.L))) := Nat.mul_le_mul_left _ hb
    _ = _ := by ac_rfl

#print axioms counts_support
#print axioms height_average
#print axioms height_energy
#print axioms terminal_mesh
#print axioms reverse_peak
#print axioms prefix_counts_le
#print axioms reverse_small_ball

end Erdos845Upper.Multiplicity
