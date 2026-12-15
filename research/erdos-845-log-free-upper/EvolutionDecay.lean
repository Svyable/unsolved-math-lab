import PeakDecay

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Evolution

open Erdos845Upper Erdos845Upper.Trace Erdos845Upper.Routing
open Erdos845Upper.Ledger Erdos845Upper.Peak

/-- Common-scaled local grid laws on a finite horizon. The global charge,
comparable-block and decay estimates are deliberately not fields. -/
structure LocalEvolution where
  L : Nat
  D : Nat
  Q : Nat
  m : Nat→Nat
  w : Nat→Nat
  f : Nat→Nat→Nat
  E : Nat→Int
  positiveD : 0<D
  odd : ∀ t<L, m t%2=1
  mesh : ∀ t<L, 2*w (t+1)=m t*w t
  lower : ∀ t≤L, D≤w t
  down : ∀ t≤L, ∀ a b, a≤b→f t b≤f t a
  mass : ∀ t≤L, ∀ n, w t*prefixMass (f t) n≤D*Q
  peakMono : ∀ s t, s≤t→t≤L→f t 0≤f s 0
  energy : ∀ t≤L, 0≤E t ∧ E t≤(Q:Int)*(f t 0:Int)
  persist : ∀ t<L, ∀ n, n%m t=0 →
    jump (f t) n≤jump (f (t+1)) (nextIndex (m t) n)
  loss : ∀ t<L, ∀ r N,
    normB (row r (fun n=>if n%m t=0 then 0 else jump (f t) n) N)≤
      2*(E t-E (t+1))

theorem peak_le_scale (P : LocalEvolution) (t : Nat) (ht : t≤P.L) :
    P.f t 0≤P.Q := by
  have hm := P.mass t ht 1
  change P.w t*(0+P.f t 0)≤P.D*P.Q at hm
  rw [Nat.zero_add] at hm
  have hh := Nat.mul_le_mul_right (P.f t 0) (P.lower t ht)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hh hm) P.positiveD

/-- Restrict the actual local laws to any translated block. -/
def shifted (P : LocalEvolution) (s e N : Nat) (hs : s≤e) (he : e≤P.L) :
    Schedule where
  L := e-s
  N := N
  D := P.D
  m := fun t=>P.m (s+t)
  w := fun t=>P.w (s+t)
  j := fun t n=>jump (P.f (s+t)) n
  positiveD := P.positiveD
  odd := by
    intro t ht
    exact P.odd (s+t) (by omega)
  mesh := by
    intro t ht
    have hh := P.mesh (s+t) (by omega)
    simpa only [Nat.add_assoc] using hh
  lower := by
    intro t ht
    exact P.lower (s+t) (by omega)
  nonneg := by
    intro t ht n
    cases n with
    | zero => simp [jump]
    | succ n =>
      have hh := P.down (s+t) (by omega) n (n+1) (by omega)
      change 0≤(P.f (s+t) n:Int)-(P.f (s+t) (n+1):Int)
      omega
  persist := by
    intro t ht n hn
    have hh := P.persist (s+t) (by omega) n hn
    simpa only [Nat.add_assoc] using hh

/-- Derive the comparable-block law uniformly, including at shifted times. -/
theorem actual_comparable_block (P : LocalEvolution) (s e : Nat)
    (hs : s≤e) (he : e≤P.L) (hc : P.f s 0≤2*P.f e 0) :
    (e-s)*(P.f e 0*P.f e 0)≤1152*(P.Q*P.Q) := by
  by_cases hz : P.f e 0=0
  · simp [hz]
  · have hM : 0<P.f e 0 := by omega
    have hMQ := peak_le_scale P e he
    obtain ⟨N,hN,hNM,hNM'⟩ := radius_choice P.Q (P.f e 0) hM hMQ
    let S := shifted P s e N hs he
    have hE0 : P.E (s+0)≤2*(P.Q:Int)*(P.f e 0:Int) := by
      have hh := (P.energy s (by omega)).2
      have hci : (P.f s 0:Int)≤2*(P.f e 0:Int) := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hci (Int.natCast_nonneg P.Q)
      calc
        _ = P.E s := by rw [Nat.add_zero]
        _ ≤ (P.Q:Int)*(P.f s 0:Int) := hh
        _ ≤ (P.Q:Int)*(2*(P.f e 0:Int)) := hm
        _ = _ := by ac_rfl
    have hEL : 0≤P.E (s+S.L) := by
      have hEq : s+S.L=e := by
        change s+(e-s)=e
        omega
      rw [hEq]
      exact (P.energy e he).1
    have hlocal : ∀ t<S.L,
        normB (row S.L (active S t) S.N)≤
          2*(P.E (s+t)-P.E (s+(t+1))) := by
      intro t ht
      have hb : s+t<P.L := by
        change t<e-s at ht
        omega
      have hh := P.loss (s+t) hb S.L N
      change normB (row S.L
        (fun n=>if n%P.m (s+t)=0 then 0 else jump (P.f (s+t)) n) N)≤
          2*(P.E (s+t)-P.E (s+(t+1)))
      simpa only [Nat.add_assoc] using hh
    have h := comparable_block S (fun t=>P.f (s+t)) (fun t=>P.E (s+t))
      P.Q (P.f e 0) hN hNM hNM' hMQ
      (fun t ht a b hab => P.down (s+t) (by change t≤e-s at ht; omega) a b hab)
      (fun t ht n => P.mass (s+t) (by change t≤e-s at ht; omega) n)
      (fun t ht => P.peakMono (s+t) e (by change t≤e-s at ht; omega) he)
      (fun _ _=>rfl) hE0 hEL hlocal
    exact h

/-- Log-free inverse-square-root peak estimate from only local grid laws.
The entire first-active and comparable-block arguments are discharged. -/
theorem local_evolution_decay (P : LocalEvolution) :
    (P.L+1)*(P.f P.L 0*P.f P.L 0)≤3456*(P.Q*P.Q) := by
  exact time_halving P.L P.Q (fun t=>P.f t 0)
    (peak_le_scale P) (actual_comparable_block P)

#print axioms peak_le_scale
#print axioms actual_comparable_block
#print axioms local_evolution_decay

end Erdos845Upper.Evolution
