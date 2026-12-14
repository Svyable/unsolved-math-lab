import EvolutionDecay
import GridEnergy

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Density

open Erdos845Upper.Peak Erdos845Upper.Ledger

/-- Finite sum of cell values, using a half-open index interval. -/
def sumAt (f : Nat→Int) (a : Nat) : Nat→Int
  | 0 => 0
  | k+1 => sumAt f a k+f (a+k)

def cell (f : Nat→Nat) (i : Nat) : Int := f i

def sqCell (f : Nat→Nat) (i : Nat) : Int := cell f i*cell f i

def samples (f : Nat→Nat) (a : Nat) : Nat→List Int
  | 0 => []
  | k+1 => cell f a::samples f (a+1) k

theorem sumAt_succ_front (f : Nat→Int) (a k : Nat) :
    sumAt f a (k+1)=f a+sumAt f (a+1) k := by
  induction k with
  | zero => simp [sumAt]
  | succ k ih =>
    change sumAt f a (k+1)+f (a+(k+1))=
      f a+(sumAt f (a+1) k+f ((a+1)+k))
    rw [ih,show a+(k+1)=(a+1)+k by omega]
    omega

theorem sumAt_add (f : Nat→Int) (a k l : Nat) :
    sumAt f a (k+l)=sumAt f a k+sumAt f (a+k) l := by
  induction l with
  | zero => simp [sumAt]
  | succ l ih =>
    change sumAt f a (k+l)+f (a+(k+l))=
      sumAt f a k+(sumAt f (a+k) l+f (a+k+l))
    rw [ih,Nat.add_assoc a k l]
    omega

theorem sumAt_congr (f g : Nat→Int) (a k : Nat)
    (h : ∀ i<k, f (a+i)=g (a+i)) : sumAt f a k=sumAt g a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht := ih (fun i hi=>h i (by omega))
    have he := h k (by omega)
    simp only [sumAt,ht,he]

theorem sumAt_mono (f g : Nat→Int) (a k : Nat)
    (h : ∀ i<k, f (a+i)≤g (a+i)) : sumAt f a k≤sumAt g a k := by
  induction k with
  | zero => simp [sumAt]
  | succ k ih =>
    have ht := ih (fun i hi=>h i (by omega))
    have he := h k (by omega)
    change sumAt f a k+f (a+k)≤sumAt g a k+g (a+k)
    omega

theorem sumAt_nonneg (f : Nat→Int) (a k : Nat)
    (h : ∀ i<k, 0≤f (a+i)) : 0≤sumAt f a k := by
  induction k with
  | zero => simp [sumAt]
  | succ k ih =>
    have ht := ih (fun i hi=>h i (by omega))
    have he := h k (by omega)
    change 0≤sumAt f a k+f (a+k)
    omega

theorem sumAt_const (c : Int) (a k : Nat) :
    sumAt (fun _=>c) a k=(k:Int)*c := by
  induction k with
  | zero => simp [sumAt]
  | succ k ih =>
    change sumAt (fun _=>c) a k+c=((k:Int)+1)*c
    rw [ih,Int.add_mul,Int.one_mul]

theorem sumAt_scale (c : Int) (f : Nat→Int) (a k : Nat) :
    sumAt (fun i=>c*f i) a k=c*sumAt f a k := by
  induction k with
  | zero => simp [sumAt]
  | succ k ih => simp only [sumAt,ih,Int.mul_add]

theorem sumAt_shift (f : Nat→Int) (a b k : Nat) :
    sumAt (fun i=>f (b+i)) a k=sumAt f (b+a) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumAt,ih,Nat.add_assoc]

theorem sumAt_prefix_le (f : Nat→Int) (a k l : Nat) (hkl : k≤l)
    (h : ∀ i, 0≤f i) : sumAt f a k≤sumAt f a l := by
  have he : l=k+(l-k) := by omega
  have hn := sumAt_nonneg f (a+k) (l-k) (fun i _=>h _)
  conv => rhs; rw [he,sumAt_add]
  omega

theorem samples_length (f : Nat→Nat) (a k : Nat) :
    (samples f a k).length=k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [samples,List.length_cons,ih]

theorem samples_total (f : Nat→Nat) (a k : Nat) :
    Grid.total (samples f a k)=sumAt (cell f) a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [samples,Grid.total,ih,sumAt_succ_front]

theorem samples_squares (f : Nat→Nat) (a k : Nat) :
    Grid.squares (samples f a k)=sumAt (sqCell f) a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [samples,Grid.squares,ih,sumAt_succ_front,sqCell]

theorem samples_downFrom (f : Nat→Nat) (a k : Nat)
    (h : ∀ i j, i≤j→f j≤f i) :
    Grid.DownFrom (cell f a) (samples f (a+1) k) := by
  induction k generalizing a with
  | zero => exact trivial
  | succ k ih =>
    change cell f (a+1)≤cell f a ∧ Grid.DownFrom (cell f (a+1)) (samples f (a+1+1) k)
    exact ⟨Int.ofNat_le.mpr (h a (a+1) (by omega)),ih (a+1)⟩

theorem samples_down (f : Nat→Nat) (a k : Nat)
    (h : ∀ i j, i≤j→f j≤f i) : Grid.Down (samples f a k) := by
  cases k with
  | zero => exact trivial
  | succ k => exact samples_downFrom f a k h

def slopeSq (f : Nat→Nat) (i : Nat) : Int :=
  (cell f i-cell f (i+1))*(cell f i-cell f (i+1))

theorem samples_jumpFrom (f : Nat→Nat) (a k : Nat) :
    Grid.jumpFrom (cell f a) (samples f (a+1) k)=sumAt (slopeSq f) a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change slopeSq f a+Grid.jumpFrom (cell f (a+1)) (samples f (a+1+1) k)=_
    rw [ih,sumAt_succ_front]

theorem samples_jumpEnergy (f : Nat→Nat) (a k : Nat) :
    Grid.jumpEnergy (samples f a (k+1))=sumAt (slopeSq f) a k :=
  samples_jumpFrom f a k

def blockSum (f : Nat→Nat) (m k : Nat) : Int :=
  sumAt (cell f) (k*m) m

/-- Exact average law in a common integer height scale. No rounding. -/
def Average (m : Nat) (f g : Nat→Nat) : Prop :=
  ∀ i, (m:Int)*cell g i=blockSum f m (i/2)

theorem avg_even (m : Nat) (f g : Nat→Nat) (h : Average m f g) (k : Nat) :
    (m:Int)*cell g (2*k)=blockSum f m k := by
  have he : 2*k/2=k := by omega
  simpa only [he] using h (2*k)

theorem avg_odd (m : Nat) (f g : Nat→Nat) (h : Average m f g) (k : Nat) :
    (m:Int)*cell g (2*k+1)=blockSum f m k := by
  have he : (2*k+1)/2=k := by omega
  simpa only [he] using h (2*k+1)

theorem mul_cancel_le (m : Int) (a b : Int) (hm : 0<m) (h : m*a≤m*b) :
    a≤b := by
  by_cases he : a≤b
  · exact he
  · have hh := Int.mul_lt_mul_of_pos_left (show b<a by omega) hm
    omega

theorem blockSum_mono (m : Nat) (f : Nat→Nat) (k l : Nat) (hkl : k≤l)
    (h : ∀ i j, i≤j→f j≤f i) : blockSum f m l≤blockSum f m k := by
  have hb := Nat.mul_le_mul_right m hkl
  have hsum := sumAt_mono
    (fun i=>cell f (l*m+i)) (fun i=>cell f (k*m+i)) 0 m (by
      intro i _
      exact Int.ofNat_le.mpr (h _ _ (by omega)))
  rw [sumAt_shift,sumAt_shift,Nat.add_zero,Nat.add_zero] at hsum
  exact hsum

theorem average_down (m : Nat) (f g : Nat→Nat) (hm : 0<m)
    (h : Average m f g) (hd : ∀ i j, i≤j→f j≤f i) :
    ∀ i j, i≤j→g j≤g i := by
  intro i j hij
  have hh := blockSum_mono m f (i/2) (j/2) (by omega) hd
  rw [← h i,← h j] at hh
  have hc := mul_cancel_le (m:Int) (cell g j) (cell g i) (by omega) hh
  exact Int.ofNat_le.mp hc

theorem average_peak (m : Nat) (f g : Nat→Nat) (hm : 0<m)
    (h : Average m f g) (hd : ∀ i j, i≤j→f j≤f i) : g 0≤f 0 := by
  have hh := sumAt_mono (cell f) (fun _=>cell f 0) 0 m
    (fun i _=>Int.ofNat_le.mpr (hd 0 (0+i) (by omega)))
  rw [sumAt_const] at hh
  have he : blockSum f m 0=sumAt (cell f) 0 m := by simp [blockSum]
  have hg := h 0
  simp only [Nat.zero_div] at hg
  rw [he] at hg
  rw [← hg] at hh
  exact Int.ofNat_le.mp (mul_cancel_le (m:Int) _ _ (by omega) hh)

/-- The exact prefix mass relation at every aligned cutoff. -/
theorem average_mass (m : Nat) (f g : Nat→Nat) (h : Average m f g) (B : Nat) :
    (m:Int)*sumAt (cell g) 0 (2*B)=2*sumAt (cell f) 0 (B*m) := by
  induction B with
  | zero => simp [sumAt]
  | succ B ih =>
    have h1 := avg_even m f g h B
    have h2 := avg_odd m f g h B
    rw [show 2*(B+1)=2*B+2 by omega,show (B+1)*m=B*m+m by rw [Nat.add_mul,Nat.one_mul]]
    rw [sumAt_add,sumAt_add]
    simp only [Nat.zero_add]
    -- Only two new cells are added on the output side; keep the old block opaque.
    change (m:Int)*(sumAt (cell g) 0 (2*B)+(0+cell g (2*B)+cell g (2*B+1)))=
      2*(sumAt (cell f) 0 (B*m)+sumAt (cell f) (B*m) m)
    have h1' : (m:Int)*cell g (2*B)=sumAt (cell f) (B*m) m := h1
    have h2' : (m:Int)*cell g (2*B+1)=sumAt (cell f) (B*m) m := h2
    simp only [Int.mul_add,ih,h1',h2']
    omega

/-- At aligned boundaries averaging can only increase the jump. -/
theorem average_persist (m : Nat) (f g : Nat→Nat) (hm : 0<m)
    (h : Average m f g) (hd : ∀ i j, i≤j→f j≤f i)
    (n : Nat) (hn : n%m=0) :
    jump f n≤jump g (Erdos845Upper.Trace.nextIndex m n) := by
  by_cases hz : n=0
  · subst n
    simp [jump,Erdos845Upper.Trace.nextIndex]
  · let k := n/m
    have hmul : n=k*m := by
      have hh := Nat.mod_add_div n m
      rw [hn,Nat.zero_add,Nat.mul_comm m] at hh
      exact hh.symm
    have hk : 0<k := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he,Nat.zero_mul] at hmul
      exact hz hmul
    have hprev : (k-1)*m+m=n := by
      calc
        _ = ((k-1)+1)*m := by rw [Nat.add_mul,Nat.one_mul]
        _ = k*m := by rw [show k-1+1=k by omega]
        _ = n := hmul.symm
    have hleft := sumAt_mono (fun _=>cell f (n-1)) (cell f) ((k-1)*m) m
      (fun i hi=>Int.ofNat_le.mpr (hd _ _ (by omega)))
    have hright := sumAt_mono (cell f) (fun _=>cell f n) n m
      (fun i _=>Int.ofNat_le.mpr (hd _ _ (by omega)))
    rw [sumAt_const] at hleft hright
    have hg1 := avg_odd m f g h (k-1)
    have hg2 := avg_even m f g h k
    have hg1' : (m:Int)*cell g (2*k-1)=sumAt (cell f) ((k-1)*m) m := by
      simpa only [blockSum,show 2*(k-1)+1=2*k-1 by omega] using hg1
    have hg2' : (m:Int)*cell g (2*k)=sumAt (cell f) n m := by
      rw [hmul]
      exact hg2
    rw [← hg1'] at hleft
    rw [← hg2'] at hright
    have hc1 := mul_cancel_le (m:Int) _ _ (by omega) hleft
    have hc2 := mul_cancel_le (m:Int) _ _ (by omega) hright
    have hj (u : Nat→Nat) (i : Nat) (hi : 0<i) : jump u i=cell u (i-1)-cell u i := by
      cases i with
      | zero => omega
      | succ i => rfl
    change jump f n≤jump g (2*k)
    rw [hj f n (by omega),hj g (2*k) (by omega)]
    omega

/-- A single block of the actual average pays its internal slope energy.
No assumption about a globally assembled energy inequality. -/
theorem average_block_loss (m : Nat) (f g : Nat→Nat) (hm : 0<m)
    (h : Average m f g) (hd : ∀ i j, i≤j→f j≤f i) (k : Nat) :
    sumAt (slopeSq f) (k*m) (m-1)≤
      2*(sumAt (sqCell f) (k*m) m-(m:Int)*sqCell g (2*k)) := by
  have hraw := Grid.block_energy_loss (samples f (k*m) m) (samples_down f (k*m) m hd)
  rw [samples_length] at hraw
  unfold Grid.blockLoss at hraw
  rw [samples_length,samples_total,samples_squares] at hraw
  have hj : Grid.jumpEnergy (samples f (k*m) m)=sumAt (slopeSq f) (k*m) (m-1) := by
    have he : m-1+1=m := by omega
    calc
      _ = Grid.jumpEnergy (samples f (k*m) (m-1+1)) := by rw [he]
      _ = _ := samples_jumpEnergy f (k*m) (m-1)
  -- Directly use the positive-length form to avoid dependent index transport.
  rw [hj] at hraw
  have he : sumAt (cell f) (k*m) m=(m:Int)*cell g (2*k) := (avg_even m f g h k).symm
  rw [he] at hraw
  have hh : (m:Int)*sumAt (slopeSq f) (k*m) (m-1)≤
      (m:Int)*(2*(sumAt (sqCell f) (k*m) m-(m:Int)*sqCell g (2*k))) := by
    have heq : 2*((m:Int)*sumAt (sqCell f) (k*m) m-
        ((m:Int)*cell g (2*k))*((m:Int)*cell g (2*k))) =
        (m:Int)*(2*(sumAt (sqCell f) (k*m) m-(m:Int)*sqCell g (2*k))) := by
      generalize sumAt (sqCell f) (k*m) m = S
      unfold sqCell
      grind only
    rw [← heq]
    exact hraw
  exact mul_cancel_le (m:Int) _ _ (by omega) hh

#print axioms average_down
#print axioms average_peak
#print axioms average_mass
#print axioms average_persist
#print axioms average_block_loss

end Erdos845Upper.Density
