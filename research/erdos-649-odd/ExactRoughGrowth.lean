/-
Exact factor-preserving growth in the mixed order-one sector.
Positive exponent lifting preserves the ENTIRE old predecessor as a divisor
and all valuations below any chosen finite cutoff, while introducing
arbitrarily many distinct new prime divisors. This is an unconditional
growth theorem on constructed extensions, not a global exclusion theorem.
-/
import SignedLatticeEscape
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace Erdos649RoughGrowth

def N (a b : ℕ) : ℕ := 2^a * 3^b - 1

theorem product_pos (a b : ℕ) : 0 < (2:ℕ)^a * 3^b :=
  Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)

theorem successor_eq (a b : ℕ) : N a b + 1 = 2^a * 3^b :=
  Nat.sub_add_cancel (product_pos a b)

theorem predecessor_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < N a b := by
  have h2 : 2 ≤ (2:ℕ)^a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h3 : 3 ≤ (3:ℕ)^b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) hb
  have h6 : 2*3 ≤ (2:ℕ)^a * 3^b := Nat.mul_le_mul h2 h3
  unfold N
  omega

theorem predecessor_not_even (a b : ℕ) (ha : 0 < a) :
    ¬ 2 ∣ N a b := by
  intro h
  have hd : 2 ∣ N a b+1 := by
    rw [successor_eq]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl (2:ℕ)) ha.ne') _
  have he := Nat.dvd_sub hd h
  rw [Nat.add_sub_cancel_left] at he
  exact (by decide : ¬ (2:ℕ) ∣ 1) he

/-- A factorial period works for every odd modulus bounded by the cutoff,
including composite moduli and prime powers. -/
theorem factorial_period (K d : ℕ) (hd : 0 < d) (hdK : d ≤ K)
    (hodd : ¬ 2 ∣ d) :
    d ∣ (2:ℕ)^K.factorial-1 := by
  have hc : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  have hphi : 0 < d.totient := Nat.totient_pos.mpr hd
  obtain ⟨j,hj⟩ := Nat.dvd_factorial hphi ((Nat.totient_le d).trans hdK)
  have hp : (2:ℕ)^d.totient ≡ 1 [MOD d] := Nat.ModEq.pow_totient hc
  have hq : (2:ℕ)^K.factorial ≡ 1 [MOD d] := by
    rw [hj,pow_mul]
    simpa only [one_pow] using hp.pow j
  exact hq.symm.dvd'

theorem extension_identity (a b k : ℕ) :
    N (a+k) b = N a b + (N a b+1)*(2^k-1) := by
  have hpos : 0 < (2:ℕ)^k := pow_pos (by decide) _
  have hsum : 2^k = 1+(2^k-1) := by omega
  have h : N (a+k) b+1 = (N a b+1)*2^k := by
    rw [successor_eq,successor_eq,pow_add]
    ac_rfl
  have h' : (N a b+1)*2^k = (N a b+1)+(N a b+1)*(2^k-1) := by
    calc
      (N a b+1)*2^k = (N a b+1)*(1+(2^k-1)) := by rw [← hsum]
      _ = _ := by rw [Nat.mul_add,mul_one]
  omega

/-- Exact multiplicative extension: all prime factors of the new quotient
lie strictly above H, while the exponent gcd remains unchanged. -/
theorem rough_extension (a b H : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ A c : ℕ, a < A ∧ A.gcd b = a.gcd b ∧
      N A b = N a b*c ∧ 1 < c ∧
      ∀ r : ℕ, r.Prime → r ∣ c → H < r := by
  let m := N a b
  let K := max (m*H) (max b m)
  let A := a+K.factorial
  have hm : 0 < m := predecessor_pos a b ha hb
  have hmK : m ≤ K := (le_max_right b m).trans (le_max_right _ _)
  have hbK : b ≤ K := (le_max_left b m).trans (le_max_right _ _)
  have hHK : m*H ≤ K := le_max_left _ _
  have hk : 0 < K.factorial := Nat.factorial_pos K
  have hA : a < A := by dsimp [A]; omega
  have hG : A.gcd b = a.gcd b := by
    obtain ⟨j,hj⟩ := Nat.dvd_factorial hb hbK
    dsimp only [A]
    rw [hj, Nat.mul_comm b j, Nat.gcd_add_mul_right_left]
  have hm2 : ¬ 2 ∣ m := predecessor_not_even a b ha
  have he : N A b = m+(m+1)*(2^K.factorial-1) := extension_identity a b K.factorial
  have hper := factorial_period K m hm hmK hm2
  have hmd : m ∣ N A b := by
    rw [he]
    exact Nat.dvd_add (dvd_refl m) (dvd_mul_of_dvd_right hper _)
  obtain ⟨c,hc⟩ := hmd
  have hp2 : 2 ≤ (2:ℕ)^K.factorial := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hgt : m < N A b := by
    rw [he]
    have hpos := Nat.mul_pos (by omega : 0 < m+1) (by omega : 0 < 2^K.factorial-1)
    omega
  have hcgt : 1 < c := by
    by_contra! h
    have hh := Nat.mul_le_mul_left m h
    rw [← hc,mul_one] at hh
    omega
  refine ⟨A,c,hA,hG,hc,hcgt,?_⟩
  intro r hr hrc
  by_contra! hrH
  have hr2 : r ≠ 2 := by
    intro hh
    subst r
    apply predecessor_not_even A b (ha.trans hA)
    rw [hc]
    exact dvd_mul_of_dvd_right hrc m
  have hrnot : ¬ 2 ∣ r := by
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
  have hodd : ¬ 2 ∣ m*r := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact hm2 h
    · exact hrnot h
  have hmrK : m*r ≤ K := (Nat.mul_le_mul_left m hrH).trans hHK
  have hp := factorial_period K (m*r) (Nat.mul_pos hm hr.pos) hmrK hodd
  have hd1 : m*r ∣ N A b := by
    rw [hc]
    exact Nat.mul_dvd_mul_left m hrc
  have hd2 : m*r ∣ (m+1)*(2^K.factorial-1) := dvd_mul_of_dvd_right hp _
  have hh := Nat.dvd_sub hd1 hd2
  rw [he,Nat.add_sub_cancel] at hh
  have hle := Nat.le_of_dvd hm hh
  have hlt := Nat.mul_lt_mul_of_pos_left hr.one_lt hm
  rw [mul_one] at hlt
  omega

/-- A rough quotient preserves the precise multiplicities, not merely
the presence or absence, of every prime in the protected window. -/
theorem window_valuation (m n c H : ℕ) (hm : m ≠ 0) (hc : c ≠ 0)
    (he : n=m*c) (hrough : ∀ r : ℕ, r.Prime → r ∣ c → H < r) :
    ∀ r : ℕ, r ≤ H → n.factorization r = m.factorization r := by
  intro r hrH
  have hz : c.factorization r = 0 := by
    by_cases hr : r.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      exact (not_lt_of_ge hrH) (hrough r hr h)
    · exact Nat.factorization_eq_zero_of_not_prime _ hr
  rw [he,Nat.factorization_mul hm hc,Finsupp.add_apply,hz,add_zero]

/-- Protecting every old prime forces strict growth of the number of
distinct prime divisors in the new actual endpoint. -/
theorem distinct_prime_growth (m n c : ℕ) (hm : m ≠ 0) (hc : 1 < c)
    (he : n=m*c) (hrough : ∀ r : ℕ, r.Prime → r ∣ c → m.maxPrimeFac < r) :
    m.primeFactors.card+1 ≤ n.primeFactors.card := by
  have hn : n ≠ 0 := by rw [he]; exact mul_ne_zero hm (by omega)
  obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
  have hpnot : p ∉ m.primeFactors := by
    intro hh
    have hpd := Nat.dvd_of_mem_primeFactors hh
    exact (not_lt_of_ge (Nat.le_maxPrimeFac hm hp hpd)) (hrough p hp hpc)
  have hpin : p ∈ n.primeFactors := by
    apply hp.mem_primeFactors _ hn
    rw [he]
    exact dvd_mul_of_dvd_right hpc m
  have hsub : m.primeFactors ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    apply hrp.mem_primeFactors _ hn
    rw [he]
    exact dvd_mul_of_dvd_left hrd c
  have hi : insert p m.primeFactors ⊆ n.primeFactors :=
    Finset.insert_subset hpin hsub
  have hh := Finset.card_le_card hi
  rw [Finset.card_insert_of_notMem hpnot] at hh
  exact hh

/-- Arbitrarily many fresh distinct prime factors at fixed b, while
keeping the exact starting valuations in any prescribed window and
the original exponent gcd. Every produced number is an actual mixed
predecessor. No conjectural prime-factor-growth bound is used. -/
theorem unbounded_distinct_prime_extension (a b H k : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ A : ℕ, a ≤ A ∧ A.gcd b = a.gcd b ∧
      N a b ∣ N A b ∧
      (∀ r : ℕ, r ≤ H → (N A b).factorization r = (N a b).factorization r) ∧
      (N a b).primeFactors.card+k ≤ (N A b).primeFactors.card := by
  induction k with
  | zero => exact ⟨a,le_rfl,rfl,dvd_refl _,fun _ _ => rfl,by simp⟩
  | succ k ih =>
    obtain ⟨A,hA,hG,hdiv,hval,hcard⟩ := ih
    have hAp : 0 < A := ha.trans_le hA
    let T := max H (N A b).maxPrimeFac
    obtain ⟨B,c,hAB,hGB,he,hc,hrough⟩ := rough_extension A b T hAp hb
    have hm := (predecessor_pos A b hAp hb).ne'
    have hnew := window_valuation (N A b) (N B b) c T hm (by omega) he hrough
    have hgrowth := distinct_prime_growth (N A b) (N B b) c hm hc he
      (fun r hr hd => (le_max_right _ _).trans_lt (hrough r hr hd))
    refine ⟨B,hA.trans hAB.le,hGB.trans hG,?_,?_,?_⟩
    · apply dvd_trans hdiv
      rw [he]
      exact dvd_mul_right _ _
    · intro r hrH
      exact (hnew r (hrH.trans (le_max_left _ _))).trans (hval r hrH)
    · omega

/-- All growth happens within the primitive order-one sector when the
starting exponent pair is primitive and the target prime divides it. -/
theorem primitive_order_one_growth (a b p H k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hp : p.Prime) (hpd : p ∣ N a b) :
    ∃ A : ℕ, a ≤ A ∧ Nat.Coprime A b ∧
      orderOf ((2^A*3^b : ℕ) : ZMod p) = 1 ∧
      (N A b+1).maxPrimeFac = 3 ∧ N a b ∣ N A b ∧
      (∀ r : ℕ, r ≤ H → (N A b).factorization r = (N a b).factorization r) ∧
      (N a b).primeFactors.card+k ≤ (N A b).primeFactors.card := by
  obtain ⟨A,hA,hG,hdiv,hval,hcard⟩ :=
    unbounded_distinct_prime_extension a b H k ha hb
  have hAp := ha.trans_le hA
  have hcopA : Nat.Coprime A b := by
    change A.gcd b=1
    rw [hG]
    exact hcop
  have hd := dvd_trans hpd hdiv
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hp1 : 1 ≤ (2:ℕ)^A*3^b := product_pos A b
  change ((2^A*3^b-1 : ℕ) : ZMod p)=0 at hzero
  rw [Nat.cast_sub hp1,Nat.cast_one,sub_eq_zero] at hzero
  refine ⟨A,hA,hcopA,orderOf_eq_one_iff.mpr hzero,?_,hdiv,hval,hcard⟩
  rw [successor_eq]
  exact Erdos649Signed.mixed_max_three A b hAp hb

#print axioms product_pos
#print axioms successor_eq
#print axioms predecessor_pos
#print axioms predecessor_not_even
#print axioms factorial_period
#print axioms extension_identity
#print axioms rough_extension
#print axioms window_valuation
#print axioms distinct_prime_growth
#print axioms unbounded_distinct_prime_extension
#print axioms primitive_order_one_growth

end Erdos649RoughGrowth
