import GlobalLedger

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Peak

open Erdos845Upper Erdos845Upper.Routing Erdos845Upper.Ledger Erdos845Upper.Trace

/-- Height numerators of the first n cells, in a common positive scale. -/
def prefixMass (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixMass f n + f n

def jump (f : Nat → Nat) : Nat → Int
  | 0 => 0
  | n+1 => (f n : Int) - (f (n+1) : Int)

theorem prefixMass_lower (f : Nat→Nat) (a n : Nat)
    (h : ∀ i<n, a≤f i) : n*a≤prefixMass f n := by
  induction n with
  | zero => simp [prefixMass]
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    simp only [prefixMass,Nat.add_mul,Nat.one_mul]
    omega

/-- At the last boundary inside a physical radius ND, the following
cell has height at most Q/N, by mass and monotonicity alone. -/
theorem near_height (f : Nat→Nat) (w D Q N : Nat)
    (hD : 0<D) (hw : 0<w)
    (hdown : ∀ a b, a≤b→f b≤f a)
    (hmass : ∀ n, w*prefixMass f n≤D*Q) :
    N*f (N*D/w)≤Q := by
  let k := N*D/w
  have hnext : N*D<(k+1)*w :=
    (Nat.div_lt_iff_lt_mul hw).mp (show N*D/w<k+1 by change k<k+1; omega)
  have hp := prefixMass_lower f (f k) (k+1)
    (fun i hi => hdown i k (by omega))
  have h1 : (N*D)*f k≤((k+1)*w)*f k :=
    Nat.mul_le_mul_right (f k) (Nat.le_of_lt hnext)
  have h2 : ((k+1)*w)*f k≤D*Q := by
    calc
      _ = w*((k+1)*f k) := by ac_rfl
      _ ≤ w*prefixMass f (k+1) := Nat.mul_le_mul_left w hp
      _ ≤ D*Q := hmass _
  have hc : D*(N*f k)≤D*Q := by
    calc
      _ = (N*D)*f k := by ac_rfl
      _ ≤ _ := Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left hc hD

def rowSources (t : Nat) : Nat→List Source
  | 0 => []
  | n+1 => (t,n+1)::rowSources t n

def earlySources (S : Schedule) : Nat→List Source
  | 0 => []
  | k+1 => rowSources k (S.N*S.D/S.w k) ++ earlySources S k

theorem rowSources_bounds (t n : Nat) (s : Source) (h : s∈rowSources t n) :
    s.1=t ∧ 0<s.2 ∧ s.2≤n := by
  induction n with
  | zero => simp [rowSources] at h
  | succ n ih =>
    simp only [rowSources,List.mem_cons] at h
    rcases h with he|he
    · subst s
      exact ⟨rfl,Nat.succ_pos n,Nat.le_refl _⟩
    · obtain ⟨ha,hb,hc⟩ := ih he
      exact ⟨ha,hb,by omega⟩

theorem rowSources_nodup (t n : Nat) : (rowSources t n).Nodup := by
  induction n with
  | zero => simp [rowSources]
  | succ n ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro h
    have hh := (rowSources_bounds t n (t,n+1) h).2.2
    change n+1≤n at hh
    omega

theorem earlySources_bounds (S : Schedule) (k : Nat) (s : Source)
    (h : s∈earlySources S k) :
    s.1<k ∧ 0<s.2 ∧ s.2≤S.N*S.D/S.w s.1 := by
  induction k with
  | zero => simp [earlySources] at h
  | succ k ih =>
    simp only [earlySources,List.mem_append] at h
    rcases h with he|he
    · obtain ⟨ht,hp,hn⟩ := rowSources_bounds k _ s he
      refine ⟨by omega,hp,?_⟩
      rw [ht]
      exact hn
    · obtain ⟨ht,hp,hn⟩ := ih he
      exact ⟨by omega,hp,hn⟩

theorem earlySources_nodup (S : Schedule) (k : Nat) : (earlySources S k).Nodup := by
  induction k with
  | zero => simp [earlySources]
  | succ k ih =>
    rw [earlySources,List.nodup_append]
    refine ⟨rowSources_nodup _ _,ih,?_⟩
    intro a ha b hb he
    have hta := (rowSources_bounds k _ a ha).1
    have htb := (earlySources_bounds S k b hb).1
    rw [he] at hta
    omega

/-- Use N steps as the deadline. This avoids logarithms while preserving
the final inverse-square-root estimate (the short-block case pays for N). -/
theorem earlySources_eligible (S : Schedule) :
    ∀ s∈earlySources S (S.L-S.N), Eligible S s := by
  intro s hs
  obtain ⟨ht,hn,hb⟩ := earlySources_bounds S _ s hs
  have hD := S.positiveD
  have hw : 0<S.w s.1 := by
    have h := S.lower s.1 (by omega)
    omega
  have hrad := (Nat.le_div_iff_mul_le hw).mp hb
  have hp : S.N<2^S.N := Nat.lt_pow_self (by decide)
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show S.N≤S.L-s.1 by omega)
  exact ⟨by omega,hn,hrad,Nat.lt_of_lt_of_le hp hpow⟩

theorem row_jump_sum (S : Schedule) (f : Nat→Nat→Nat) (t n : Nat)
    (hj : ∀ u, S.j t u=jump (f t) u) :
    sumBy (fun s : Source=>S.j s.1 s.2) (rowSources t n) =
      (f t 0:Int)-(f t n:Int) := by
  induction n with
  | zero => simp [rowSources,sumBy]
  | succ n ih =>
    change S.j t (n+1)+sumBy (fun s : Source=>S.j s.1 s.2) (rowSources t n) =
      (f t 0:Int)-(f t (n+1):Int)
    rw [hj,ih]
    simp only [jump]
    omega

/-- Build the near-origin source mass from the actual finite source list;
no lower bound on the total charge is postulated. -/
theorem early_mass (S : Schedule) (f : Nat→Nat→Nat) (Q M K : Nat)
    (hN : 0<S.N) (hNM : 2*Q≤S.N*M) (hK : K≤S.L)
    (hdown : ∀ t≤S.L, ∀ a b, a≤b→f t b≤f t a)
    (hmass : ∀ t≤S.L, ∀ n, S.w t*prefixMass (f t) n≤S.D*Q)
    (hpeak : ∀ t≤S.L, M≤f t 0)
    (hj : ∀ t u, S.j t u=jump (f t) u) :
    (K:Int)*(M:Int)≤2*sumBy (fun s : Source=>S.j s.1 s.2) (earlySources S K) := by
  induction K with
  | zero => simp [earlySources,sumBy]
  | succ K ih =>
    have ht := ih (by omega)
    have hw : 0<S.w K := by
      have h := S.lower K (by omega)
      have hD := S.positiveD
      omega
    let n := S.N*S.D/S.w K
    have hnear : S.N*f K n≤Q :=
      near_height (f K) (S.w K) S.D Q S.N S.positiveD hw
        (hdown K (by omega)) (hmass K (by omega))
    have hle : S.N*(2*f K n)≤S.N*M := by
      calc
        _ = 2*(S.N*f K n) := by ac_rfl
        _ ≤ 2*Q := Nat.mul_le_mul_left 2 hnear
        _ ≤ _ := hNM
    have hheight := Nat.le_of_mul_le_mul_left hle hN
    have hp := hpeak K (by omega)
    have hrow := row_jump_sum S f K n (hj K)
    change ((K:Int)+1)*(M:Int) ≤
      2*sumBy (fun s : Source=>S.j s.1 s.2)
        (rowSources K n ++ earlySources S K)
    rw [sumBy_append,hrow,Int.add_mul,Int.one_mul]
    omega

/-- A positive terminal height M admits an integer radius with NM between
2Q and 3Q. The extra cell handles the exact integral division boundary. -/
theorem radius_choice (Q M : Nat) (hM : 0<M) (hMQ : M≤Q) :
    ∃ N : Nat, 0<N ∧ 2*Q≤N*M ∧ N*M≤3*Q := by
  refine ⟨2*Q/M+1,Nat.succ_pos _,?_,?_⟩
  · have h := (Nat.div_lt_iff_lt_mul hM).mp (show 2*Q/M<2*Q/M+1 by omega)
    omega
  · have h := Nat.div_mul_le_self (2*Q) M
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- Exact cancellation of the long-block polynomial budget. -/
theorem long_budget (L N Q M A : Nat) (hL : 0<L)
    (hmass : L*M≤4*A) (hcharge : A*A≤24*N*L*Q*M)
    (hNM : N*M≤3*Q) :
    L*(M*M)≤1152*(Q*Q) := by
  have hs := Nat.mul_self_le_mul_self hmass
  have hscale := Nat.mul_le_mul_left 16 hcharge
  have hnm := Nat.mul_le_mul_left (384*L*Q) hNM
  have htotal : L*(L*(M*M))≤L*(1152*(Q*Q)) := by
    calc
      _ = (L*M)*(L*M) := by ac_rfl
      _ ≤ (4*A)*(4*A) := hs
      _ = 16*(A*A) := by
        calc
          _ = (4*4)*(A*A) := by ac_rfl
          _ = _ := rfl
      _ ≤ 16*(24*N*L*Q*M) := hscale
      _ = (384*L*Q)*(N*M) := by
        calc
          _ = (16*24)*L*Q*(N*M) := by ac_rfl
          _ = _ := rfl
      _ ≤ (384*L*Q)*(3*Q) := hnm
      _ = L*(1152*(Q*Q)) := by
        calc
          _ = L*((384*3)*(Q*Q)) := by ac_rfl
          _ = _ := rfl
  exact Nat.le_of_mul_le_mul_left htotal hL

theorem short_budget (L N Q M : Nat) (hL : L≤2*N)
    (hNM : N*M≤3*Q) (hM : M≤Q) :
    L*(M*M)≤1152*(Q*Q) := by
  calc
    _ ≤ (2*N)*(M*M) := Nat.mul_le_mul_right _ hL
    _ = (2*M)*(N*M) := by ac_rfl
    _ ≤ (2*M)*(3*Q) := Nat.mul_le_mul_left _ hNM
    _ ≤ (2*Q)*(3*Q) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM)
    _ = 6*(Q*Q) := by
      calc
        _ = (2*3)*(Q*Q) := by ac_rfl
        _ = _ := rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- The local grid laws plus the actual routed ledger prove a quantitative
comparable-block estimate. Energy is scaled so the normalized mesh floor
is one; all height numerators use the same denominator Q. -/
theorem comparable_block (S : Schedule) (f : Nat→Nat→Nat) (E : Nat→Int)
    (Q M : Nat) (hN : 0<S.N) (hNM : 2*Q≤S.N*M) (hNM' : S.N*M≤3*Q)
    (hM : M≤Q)
    (hdown : ∀ t≤S.L, ∀ a b, a≤b→f t b≤f t a)
    (hmass : ∀ t≤S.L, ∀ n, S.w t*prefixMass (f t) n≤S.D*Q)
    (hpeak : ∀ t≤S.L, M≤f t 0)
    (hj : ∀ t u, S.j t u=jump (f t) u)
    (hE0 : E 0≤2*(Q:Int)*(M:Int)) (hEL : 0≤E S.L)
    (hlocal : ∀ t<S.L, normB (row S.L (active S t) S.N)≤2*(E t-E (t+1))) :
    S.L*(M*M)≤1152*(Q*Q) := by
  by_cases hshort : S.L≤2*S.N
  · exact short_budget S.L S.N Q M hshort hNM' hM
  · let src := earlySources S (S.L-S.N)
    let a := sumBy (fun s : Source=>S.j s.1 s.2) src
    have he : ∀ s∈src, Eligible S s := earlySources_eligible S
    have hnon : 0≤a := sumBy_nonneg _ _ (fun s hs=>S.nonneg s.1 (he s hs).1 s.2)
    let A := a.toNat
    have ha : (A:Int)=a := by omega
    have hm := early_mass S f Q M (S.L-S.N) hN hNM (by omega)
      hdown hmass hpeak hj
    change ((S.L-S.N:Nat):Int)*(M:Int)≤2*a at hm
    have hmassNat : (S.L-S.N)*M≤2*A := by
      have hh : (((S.L-S.N)*M:Nat):Int)≤((2*A:Nat):Int) := by
        simp only [Int.natCast_mul,ha]
        exact hm
      omega
    have hmassLong : S.L*M≤4*A := by
      have h1 := Nat.mul_le_mul_right M (show S.L≤2*(S.L-S.N) by omega)
      have h2 := Nat.mul_le_mul_left 2 hmassNat
      have h3 : (2*(S.L-S.N))*M=2*((S.L-S.N)*M) := by ac_rfl
      rw [h3] at h1
      omega
    have hcharge := global_charge_bound S src E (earlySources_nodup S _) he hlocal
    change a^2≤(6*(S.N:Int)*(S.L:Int))*(2*(E 0-E S.L)) at hcharge
    have hW : 0≤6*(S.N:Int)*(S.L:Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    have hE : 2*(E 0-E S.L)≤4*(Q:Int)*(M:Int) := by
      have hx : 4*(Q:Int)*(M:Int)=2*(2*(Q:Int)*(M:Int)) := by grind only
      rw [hx]
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left hE hW
    have hc : (A:Int)*(A:Int)≤24*(S.N:Int)*(S.L:Int)*(Q:Int)*(M:Int) := by
      rw [ha]
      calc
        _ = a^2 := by simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
        _ ≤ _ := hcharge
        _ ≤ _ := hmul
        _ = _ := by grind only
    have hcNat : A*A≤24*S.N*S.L*Q*M := by
      have hh : ((A*A:Nat):Int)≤((24*S.N*S.L*Q*M:Nat):Int) := by
        simp only [Int.natCast_mul]
        exact hc
      omega
    exact long_budget S.L S.N Q M A (by omega) hmassLong hcNat hNM'

/-- Abstract time-halving closure: every comparable block pays its
terminal height squared, and every other block has a factor-two drop.
No asymptotic real analysis is needed. -/
theorem time_halving (L Q : Nat) (M : Nat→Nat)
    (hmax : ∀ t≤L, M t≤Q)
    (hblock : ∀ s e, s≤e→e≤L→M s≤2*M e→(e-s)*(M e*M e)≤1152*(Q*Q)) :
    (L+1)*(M L*M L)≤3456*(Q*Q) := by
  have aux : ∀ n e : Nat, e≤n→e≤L→(e+1)*(M e*M e)≤3456*(Q*Q) := by
    intro n
    induction n with
    | zero =>
      intro e he hL
      have he0 : e=0 := by omega
      subst e
      have h := Nat.mul_self_le_mul_self (hmax 0 hL)
      simp only [Nat.zero_add,Nat.one_mul]
      exact Nat.le_trans h (by
        have hh := Nat.mul_le_mul_right (Q*Q) (show 1≤3456 by decide)
        simpa only [Nat.one_mul] using hh)
    | succ n ih =>
      intro e he hL
      by_cases h : e≤n
      · exact ih e h hL
      · have heq : e=n+1 := by omega
        subst e
        let s := (n+1)/2
        have hs : s≤n := by omega
        by_cases hc : M s≤2*M (n+1)
        · have hb := hblock s (n+1) (by omega) hL hc
          calc
            _ ≤ (3*(n+1-s))*(M (n+1)*M (n+1)) := by
              apply Nat.mul_le_mul_right
              omega
            _ = 3*((n+1-s)*(M (n+1)*M (n+1))) := by ac_rfl
            _ ≤ 3*(1152*(Q*Q)) := Nat.mul_le_mul_left 3 hb
            _ = 3456*(Q*Q) := by rw [← Nat.mul_assoc]
        · have hh := ih s hs (by omega)
          have hsq := Nat.mul_self_le_mul_self (show 2*M (n+1)≤M s by omega)
          have hcoef : n+1+1≤4*(s+1) := by omega
          calc
            _ ≤ (4*(s+1))*(M (n+1)*M (n+1)) := Nat.mul_le_mul_right _ hcoef
            _ = (s+1)*((2*M (n+1))*(2*M (n+1))) := by
              calc
                _ = ((2*2)*(s+1))*(M (n+1)*M (n+1)) := rfl
                _ = _ := by ac_rfl
            _ ≤ (s+1)*(M s*M s) := Nat.mul_le_mul_left _ hsq
            _ ≤ _ := hh
  exact aux L L (by omega) (by omega)

#print axioms near_height
#print axioms earlySources_nodup
#print axioms earlySources_eligible
#print axioms row_jump_sum
#print axioms early_mass
#print axioms radius_choice
#print axioms long_budget
#print axioms short_budget
#print axioms comparable_block
#print axioms time_halving

end Erdos845Upper.Peak
