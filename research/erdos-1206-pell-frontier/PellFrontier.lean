import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos1206.PellFrontier

/-- Exact elimination of the pair sum C. The power of k in the
last term is four. -/
theorem corrected_pell (k a B C D : ℤ)
    (hA : a*C=6*k*(B^2+12*k^2))
    (hD : D^2=6*k*C+36*k^2+B^2+a) :
    a*D^2-(a+36*k^2)*B^2=a^2+36*k^2*a+432*k^4 := by
  linear_combination a*hD + 6*k*hA

theorem cube_pell_parameters (x y z t k : ℤ)
    (hk : 0 < k) (hC : 0 < z+t)
    (hsum : x+y=z+t+6*k)
    (hcol : x^3+y^3=z^3+t^3) :
    ∃ a : ℤ, 0<a ∧ a*(z+t)=6*k*((x-y)^2+12*k^2) ∧
      (z-t)^2=6*k*(z+t)+36*k^2+(x-y)^2+a ∧
      a*(z-t)^2-(a+36*k^2)*(x-y)^2=a^2+36*k^2*a+432*k^4 := by
  let B := x-y
  let C := z+t
  let D := z-t
  let a := D^2-6*k*C-36*k^2-B^2
  have hmid : (C+6*k)^3+3*(C+6*k)*B^2=C^3+3*C*D^2 := by
    calc
      _ = (x+y)^3+3*(x+y)*(x-y)^2 := by rw [hsum]
      _ = 4*(x^3+y^3) := by ring
      _ = 4*(z^3+t^3) := by rw [hcol]
      _ = C^3+3*C*D^2 := by dsimp [C,D]; ring
  have hA : a*C=6*k*(B^2+12*k^2) := by
    dsimp [a]
    nlinarith only [hmid]
  have hD : D^2=6*k*C+36*k^2+B^2+a := by dsimp [a]; ring
  have hp : 0 < B^2+12*k^2 := by nlinarith only [sq_nonneg B,mul_pos hk hk]
  have hac : 0<a*C := hA.symm ▸ mul_pos (by omega : 0<6*k) hp
  have ha : 0<a := by
    by_contra hn
    have hbad := mul_nonpos_of_nonpos_of_nonneg (show a≤0 by omega)
      (show 0≤C by exact le_of_lt hC)
    omega
  exact ⟨a,ha,hA,hD,corrected_pell k a B C D hA hD⟩

/-- The exponent three in the published display is refuted by an actual
positive primitive collision, not just abstract Pell variables. -/
theorem printed_equation_falsifier :
    (92:ℤ)^3+60^3=99^3+29^3 ∧
      228*(70:ℤ)^2-(228+36*4^2)*32^2 =
        228^2+36*4^2*228+432*4^4 ∧
      228*(70:ℤ)^2-(228+36*4^2)*32^2 ≠
        228^2+36*4^2*228+432*4^3 := by norm_num

/-- Divisibility compression with the exact original gcd. -/
theorem gcd_quotient_factor (k C B a : ℕ)
    (hk : 0<k) (_hC : 0<C) (ha : 0<a)
    (hA : a*C=6*k*(B^2+12*k^2)) :
    ∃ h b : ℕ, 0<h ∧ 0<b ∧
      Nat.gcd (6*k) C*h=6*k ∧ a=h*b ∧
      b*C=Nat.gcd (6*k) C*(B^2+12*k^2) := by
  let g := Nat.gcd (6*k) C
  let h := 6*k/g
  let c := C/g
  have hk6 : 0<6*k := by omega
  have hg : 0<g := Nat.gcd_pos_of_pos_left C hk6
  have hh : 0<h := Nat.div_gcd_pos_of_pos_left C hk6
  have hgh : g*h=6*k := by
    simpa [g,h,Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left (6*k) C)
  have hgc : g*c=C := by
    simpa [g,c,Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right (6*k) C)
  have hcop : Nat.Coprime h c := Nat.gcd_div_gcd_div_gcd_of_pos_left hk6
  have hcan : a*c=h*(B^2+12*k^2) := by
    apply Nat.mul_left_cancel hg
    calc
      g*(a*c)=a*C := by rw [←hgc]; ring
      _ = 6*k*(B^2+12*k^2) := hA
      _ = g*(h*(B^2+12*k^2)) := by rw [←hgh]; ring
  have hdiv : h ∣ a := hcop.dvd_of_dvd_mul_right ⟨B^2+12*k^2,hcan⟩
  obtain ⟨b,hb⟩ := hdiv
  have hbpos : 0<b := by
    by_contra hn
    have hz : b=0 := by omega
    simp [hz] at hb
    omega
  refine ⟨h,b,hh,hbpos,hgh,hb,?_⟩
  apply Nat.mul_left_cancel hh
  calc
    h*(b*C)=a*C := by rw [hb]; ring
    _ = 6*k*(B^2+12*k^2) := hA
    _ = h*(g*(B^2+12*k^2)) := by rw [←hgh]; ring

/-- Finite parameter rectangle for each gcd. -/
theorem small_gcd_frame (M T k C B a : ℕ)
    (hk : 0<k) (hkT : k≤T) (hM : 12*T≤M)
    (hC : 2*M≤C) (hB : B^2≤M*T) (ha : 0<a)
    (hA : a*C=6*k*(B^2+12*k^2)) :
    ∃ h b : ℕ, 0<h ∧ 0<b ∧
      Nat.gcd (6*k) C*h=6*k ∧ a=h*b ∧
      b≤Nat.gcd (6*k) C*T := by
  have hMp : 0<M := by omega
  have hCp : 0<C := by omega
  obtain ⟨h,b,hh,hb,hgh,hab,hbudget⟩ :=
    gcd_quotient_factor k C B a hk hCp ha hA
  let g := Nat.gcd (6*k) C
  have hkk := Nat.mul_le_mul hkT hkT
  have h1 := Nat.mul_le_mul_left 12 hkk
  have h2 := Nat.mul_le_mul_right T hM
  have h12 : 12*k^2≤M*T := by nlinarith only [h1,h2]
  have hsum : B^2+12*k^2≤2*M*T := by nlinarith only [hB,h12]
  have hle : b*(2*M)≤g*(2*M*T) := by
    calc
      _ ≤ b*C := Nat.mul_le_mul_left b hC
      _ = g*(B^2+12*k^2) := hbudget
      _ ≤ _ := Nat.mul_le_mul_left g hsum
  have hbT : b≤g*T := by
    by_contra hn
    have hgt := mul_lt_mul_of_pos_right (show g*T<b by omega)
      (show 0<2*M by omega)
    nlinarith only [hle,hgt]
  exact ⟨h,b,hh,hb,hgh,hab,hbT⟩

/-- Pack a positive gcd, quotient and numerator into a fixed rectangle. -/
def pack (g h b : ℕ) : ℕ × ℕ × ℕ :=
  (g-1,g*(h-1)+(b-1)%g,(b-1)/g)

theorem pack_bounds (T G g h b : ℕ)
    (hg : 0<g) (hgG : g≤G) (hh : 0<h) (hb : 0<b)
    (hgh : g*h≤6*T) (hbT : b≤g*T) :
    (pack g h b).1<G ∧ (pack g h b).2.1<6*T ∧ (pack g h b).2.2<T := by
  have hr := Nat.mod_lt (b-1) hg
  have hsum : g*(h-1)+g=g*h := by
    rw [←Nat.mul_succ]
    congr 1
    omega
  have hlt : g*(h-1)+(b-1)%g<g*h := by omega
  have hb' : b-1<T*g := by rw [Nat.mul_comm T g]; omega
  exact ⟨by dsimp [pack]; omega,lt_of_lt_of_le hlt hgh,
    (Nat.div_lt_iff_lt_mul hg).2 hb'⟩

theorem pack_inj (g h b g' h' b' : ℕ)
    (hg : 0<g) (hh : 0<h) (hb : 0<b)
    (hg' : 0<g') (hh' : 0<h') (hb' : 0<b')
    (heq : pack g h b=pack g' h' b') :
    g=g' ∧ h=h' ∧ b=b' := by
  have hfirst := congrArg Prod.fst heq
  dsimp [pack] at hfirst
  have hgg : g=g' := by omega
  subst g'
  have hmid := congrArg (fun p : ℕ×ℕ×ℕ => p.2.1) heq
  have hlast := congrArg (fun p : ℕ×ℕ×ℕ => p.2.2) heq
  dsimp [pack] at hmid hlast
  have hr := Nat.mod_lt (b-1) hg
  have hr' := Nat.mod_lt (b'-1) hg
  have hs : g*(h-1)+g=g*h := by
    rw [←Nat.mul_succ]
    congr 1
    omega
  have hs' : g*(h'-1)+g=g*h' := by
    rw [←Nat.mul_succ]
    congr 1
    omega
  have hhh : h=h' := by
    by_contra hn
    have hd : h<h' ∨ h'<h := by omega
    rcases hd with hd | hd
    · have hm := Nat.mul_le_mul_left g (show h≤h'-1 by omega)
      omega
    · have hm := Nat.mul_le_mul_left g (show h'≤h-1 by omega)
      omega
  subst h'
  have hrem : (b-1)%g=(b'-1)%g := by omega
  have hd := Nat.div_add_mod (b-1) g
  have hd' := Nat.div_add_mod (b'-1) g
  rw [hlast,hrem] at hd
  exact ⟨rfl,rfl,by omega⟩

/-- Finite cardinal bound for arbitrary distinct parameter pairs, each
with an actual small-gcd witness. No analytic counting assumption. -/
def Admissible (T G : ℕ) (p : ℕ×ℕ) (w : ℕ×ℕ×ℕ) : Prop :=
  0<w.1 ∧ w.1≤G ∧ 0<w.2.1 ∧ 0<w.2.2 ∧
    w.1*w.2.1=6*p.1 ∧ p.1≤T ∧ w.2.2≤w.1*T ∧ p.2=w.2.1*w.2.2

theorem small_gcd_parameter_count (T G : ℕ) (S : Finset (ℕ×ℕ))
    (hs : ∀ p∈S, ∃ w, Admissible T G p w) :
    S.card≤G*(6*T)*T := by
  classical
  let w (p : ↥S) : ℕ×ℕ×ℕ := Classical.choose (hs p.val p.property)
  have hw (p : ↥S) : Admissible T G p.val (w p) :=
    Classical.choose_spec (hs p.val p.property)
  let R := (Finset.range G).product ((Finset.range (6*T)).product (Finset.range T))
  let f (p : ↥S) : ↥R :=
    ⟨pack (w p).1 (w p).2.1 (w p).2.2,by
      obtain ⟨hg,hgG,hh,hb,hgh,hkT,hbT,_⟩ := hw p
      have hle : (w p).1*(w p).2.1≤6*T := by rw [hgh]; omega
      obtain ⟨ha,hb',hc⟩ := pack_bounds T G (w p).1 (w p).2.1 (w p).2.2
        hg hgG hh hb hle hbT
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
        Finset.mem_product.2 ⟨Finset.mem_range.2 hb',Finset.mem_range.2 hc⟩⟩⟩
  have hf : Function.Injective f := by
    intro p q heq
    obtain ⟨hg,_,hh,hb,hgh,_,_,ha⟩ := hw p
    obtain ⟨hg',_,hh',hb',hgh',_,_,ha'⟩ := hw q
    have hpack : pack (w p).1 (w p).2.1 (w p).2.2 =
        pack (w q).1 (w q).2.1 (w q).2.2 := congrArg Subtype.val heq
    obtain ⟨h1,h2,h3⟩ := pack_inj _ _ _ _ _ _ hg hh hb hg' hh' hb' hpack
    rw [h1,h2] at hgh
    rw [h2,h3] at ha
    apply Subtype.ext
    exact Prod.ext (by omega) (ha.trans ha'.symm)
  calc
    S.card ≤ R.card := Finset.card_le_card_of_injective hf
    _ = (Finset.range G).card * ((Finset.range (6*T)).product (Finset.range T)).card :=
      Finset.card_product _ _
    _ = (Finset.range G).card * ((Finset.range (6*T)).card * (Finset.range T).card) :=
      congrArg (fun z : ℕ => (Finset.range G).card*z) (Finset.card_product _ _)
    _ = G*(6*T)*T := by simp only [Finset.card_range]; ring

/-- Attach the count directly to actual arithmetic frames. -/
theorem collision_parameter_count (M T G : ℕ) (S : Finset (ℕ×ℕ))
    (hM : 12*T≤M)
    (hs : ∀ p∈S, ∃ C B : ℕ, 0<p.1 ∧ p.1≤T ∧
      2*M≤C ∧ B^2≤M*T ∧ 0<p.2 ∧
      p.2*C=6*p.1*(B^2+12*p.1^2) ∧ Nat.gcd (6*p.1) C≤G) :
    S.card≤G*(6*T)*T := by
  apply small_gcd_parameter_count T G S
  intro p hp
  obtain ⟨C,B,hk,hkT,hC,hB,ha,hA,hgG⟩ := hs p hp
  have hg : 0<Nat.gcd (6*p.1) C :=
    Nat.gcd_pos_of_pos_left C (by omega)
  obtain ⟨h,b,hh,hb,hgh,hab,hbT⟩ :=
    small_gcd_frame M T p.1 C B p.2 hk hkT hM hC hB ha hA
  exact ⟨(Nat.gcd (6*p.1) C,h,b),hg,hgG,hh,hb,hgh,hkT,hbT,hab⟩

/-- The Euler/Binet seed used for the large-gcd test. -/
theorem euler_seed_identity (n : ℤ) :
    (n^3+n^2+3*n)^3+(n^3-n^2+3*n)^3 =
      (n^3+2*n^2+3)^3+(n^3-2*n^2-3)^3 := by ring

theorem euler_seed_pell (n : ℤ) :
    (n^2+3)*(4*n^2+6)^2-(4*n^2+3)*(2*n^2)^2 =
      12*(n^2+3)^2+36*n^2*(n^2+3)+36*n^4 := by ring

theorem pell_transport (P Q B D u v : ℤ)
    (hu : u^2-P*Q*v^2=1) :
    P*(u*D+Q*v*B)^2-Q*(P*v*D+u*B)^2=P*D^2-Q*B^2 := by
  linear_combination (P*D^2-Q*B^2)*hu

/-- A second norm equation comes from the opposite pair sum. -/
theorem dual_pell_frame (k a B C D : ℤ)
    (hA : a*C=6*k*(B^2+12*k^2))
    (hD : D^2=6*k*C+36*k^2+B^2+a) :
    (a+36*k^2)*(C+6*k)=6*k*(D^2+12*k^2) := by
  linear_combination hA-6*k*hD

/-- A shared divisor of the parameter and pair sum is squared in the
gap, provided it is coprime to the remaining norm and to six. -/
theorem shared_divisor_square (q k a B C : ℕ)
    (hqa : q ∣ a) (hqC : q ∣ C)
    (hq6 : Nat.Coprime q 6) (hcop : Nat.Coprime q (B^2+12*k^2))
    (hA : a*C=6*k*(B^2+12*k^2)) :
    q^2 ∣ k := by
  have hprod : q^2 ∣ a*C := by
    simpa only [pow_two] using Nat.mul_dvd_mul hqa hqC
  rw [hA] at hprod
  have hc2 : Nat.Coprime (q^2) (B^2+12*k^2) := hcop.pow_left 2
  have hd : q^2 ∣ 6*k := hc2.dvd_of_dvd_mul_right hprod
  exact (hq6.pow_left 2).dvd_of_dvd_mul_left hd

/-- Only primes away from six matter for the primitive-frame condition. -/
def PrimitivePellFrame (k C B D : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬p ∣ 6 → p ∣ 6*k → p ∣ C → p ∣ B → p ∣ D → False

theorem primitive_frame_of_roots (x y z t k B C D : ℕ)
    (hxy : x=y+B) (hzt : z=t+D) (hC : C=z+t)
    (hs : x+y=C+6*k)
    (hprim : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ y → p ∣ z → p ∣ t → False) :
    PrimitivePellFrame k C B D := by
  intro p hp hp6 hpK hpC hpB hpD
  have hp2 : ¬p ∣ 2 := by
    intro h
    exact hp6 (dvd_trans h (by decide : (2:ℕ) ∣ 6))
  have hc : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.2 hp2
  have hpA : p ∣ x+y := by rw [hs]; exact Nat.dvd_add hpC hpK
  have hp2x : p ∣ 2*x := by
    have h : 2*x=(x+y)+B := by omega
    rw [h]
    exact Nat.dvd_add hpA hpB
  have hp2y : p ∣ 2*y := by
    have h : 2*y=(x+y)-B := by omega
    rw [h]
    exact Nat.dvd_sub hpA hpB
  have hp2z : p ∣ 2*z := by
    have h : 2*z=C+D := by omega
    rw [h]
    exact Nat.dvd_add hpC hpD
  have hp2t : p ∣ 2*t := by
    have h : 2*t=C-D := by omega
    rw [h]
    exact Nat.dvd_sub hpC hpD
  exact hprim p hp (hc.dvd_of_dvd_mul_left hp2x) (hc.dvd_of_dvd_mul_left hp2y)
    (hc.dvd_of_dvd_mul_left hp2z) (hc.dvd_of_dvd_mul_left hp2t)

/-- Primitivity supplies the needed norm coprimality, rather than assuming it
for every shared divisor. -/
theorem primitive_shared_norm_coprime (q k a B C D : ℕ)
    (hprim : PrimitivePellFrame k C B D) (hq6 : Nat.Coprime q 6)
    (hqC : q ∣ C) (hqK : q ∣ 6*k) (hqa : q ∣ a)
    (hD : D^2=6*k*C+36*k^2+B^2+a) :
    Nat.Coprime q (B^2+12*k^2) := by
  apply Nat.coprime_of_dvd
  intro p hp hpq hpF
  have hp6 : ¬p ∣ 6 := by
    intro hd
    have hg : p ∣ Nat.gcd q 6 := Nat.dvd_gcd hpq hd
    have hg1 : Nat.gcd q 6=1 := hq6
    rw [hg1] at hg
    exact hp.not_dvd_one hg
  have hqk : q ∣ k := hq6.dvd_of_dvd_mul_left hqK
  have hpk : p ∣ k := dvd_trans hpq hqk
  have hpC : p ∣ C := dvd_trans hpq hqC
  have hpK : p ∣ 6*k := dvd_trans hpq hqK
  have hpa : p ∣ a := dvd_trans hpq hqa
  have hpk2 : p ∣ k^2 := by
    simpa only [pow_two] using Nat.dvd_mul_right_of_dvd hpk k
  have hp12 : p ∣ 12*k^2 := Nat.dvd_mul_left_of_dvd hpk2 12
  have hpB2 : p ∣ B^2 := by
    have hh := Nat.dvd_sub hpF hp12
    simpa using hh
  have hpB : p ∣ B := hp.dvd_of_dvd_pow hpB2
  have hp36 : p ∣ 36*k^2 := Nat.dvd_mul_left_of_dvd hpk2 36
  have hpD2 : p ∣ D^2 := by
    rw [hD]
    exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_add
      (Nat.dvd_mul_right_of_dvd hpK C) hp36) hpB2) hpa
  have hpD : p ∣ D := hp.dvd_of_dvd_pow hpD2
  exact hprim p hp hp6 hpK hpC hpB hpD

theorem primitive_shared_square (q k a B C D : ℕ)
    (hprim : PrimitivePellFrame k C B D) (hq6 : Nat.Coprime q 6)
    (hqC : q ∣ C) (hqK : q ∣ 6*k) (hqa : q ∣ a)
    (hA : a*C=6*k*(B^2+12*k^2))
    (hD : D^2=6*k*C+36*k^2+B^2+a) :
    q^2 ∣ k :=
  shared_divisor_square q k a B C hqa hqC hq6
    (primitive_shared_norm_coprime q k a B C D hprim hq6 hqC hqK hqa hD) hA

/-- Dyadic square-divisor count. The divisor may vary with the pair.
Positive quotients are packed into a rectangular finite set. -/
theorem shared_divisor_dyadic_count (T A G : ℕ) (S : Finset (ℕ×ℕ))
    (hG : 0<G)
    (hs : ∀ p∈S, ∃ q : ℕ, G≤q ∧ q<2*G ∧ 0<p.1 ∧ p.1≤T ∧
      0<p.2 ∧ p.2≤A ∧ q^2 ∣ p.1 ∧ q ∣ p.2) :
    S.card≤G*(T/G^2)*(A/G) := by
  classical
  let q (p : ↥S) : ℕ := Classical.choose (hs p.val p.property)
  have hq (p : ↥S) : G≤q p ∧ q p<2*G ∧ 0<p.val.1 ∧ p.val.1≤T ∧
      0<p.val.2 ∧ p.val.2≤A ∧ (q p)^2 ∣ p.val.1 ∧ q p ∣ p.val.2 :=
    Classical.choose_spec (hs p.val p.property)
  have hG2 : 0<G^2 := pow_pos hG 2
  have hquot (p : ↥S) : 0<p.val.1/(q p)^2 ∧ p.val.1/(q p)^2≤T/G^2 ∧
      0<p.val.2/q p ∧ p.val.2/q p≤A/G := by
    obtain ⟨hg,_,hk,hkT,ha,haA,hd,hda⟩ := hq p
    have hqp : 0<q p := by omega
    have hqp2 : 0<(q p)^2 := pow_pos hqp 2
    have hsq : G^2≤(q p)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hg hg
    exact ⟨Nat.div_pos (Nat.le_of_dvd hk hd) hqp2,
      Nat.div_le_div hkT hsq (ne_of_gt hG2),
      Nat.div_pos (Nat.le_of_dvd ha hda) hqp,
      Nat.div_le_div haA hg (ne_of_gt hG)⟩
  let R := (Finset.range G).product ((Finset.range (T/G^2)).product (Finset.range (A/G)))
  let code (p : ↥S) : ℕ×ℕ×ℕ :=
    (q p-G,p.val.1/(q p)^2-1,p.val.2/q p-1)
  let f (p : ↥S) : ↥R :=
    ⟨code p,by
      obtain ⟨hg,hg2,_,_,_,_,_,_⟩ := hq p
      obtain ⟨hk0,hk1,ha0,ha1⟩ := hquot p
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp [code]; omega),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp [code]; omega),
          Finset.mem_range.2 (by dsimp [code]; omega)⟩⟩⟩
  have hf : Function.Injective f := by
    intro p r heq
    have hc : code p=code r := congrArg Subtype.val heq
    have hfirst := congrArg Prod.fst hc
    dsimp [code] at hfirst
    have hsame : q p=q r := by
      have hp := (hq p).1
      have hr := (hq r).1
      omega
    have hmid := congrArg (fun z : ℕ×ℕ×ℕ => z.2.1) hc
    have hlast := congrArg (fun z : ℕ×ℕ×ℕ => z.2.2) hc
    dsimp [code] at hmid hlast
    have hkp := (hquot p).1
    have hkr := (hquot r).1
    have hap := (hquot p).2.2.1
    have har := (hquot r).2.2.1
    have hke : p.val.1/(q p)^2=r.val.1/(q r)^2 := by omega
    have hae : p.val.2/q p=r.val.2/q r := by omega
    obtain ⟨_,_,_,_,_,_,hpd,hpa⟩ := hq p
    obtain ⟨_,_,_,_,_,_,hrd,hra⟩ := hq r
    have hpk := Nat.div_mul_cancel hpd
    have hrk := Nat.div_mul_cancel hrd
    have hpa' := Nat.div_mul_cancel hpa
    have hra' := Nat.div_mul_cancel hra
    rw [hke,hsame] at hpk
    rw [hae,hsame] at hpa'
    apply Subtype.ext
    exact Prod.ext (hpk.symm.trans hrk) (hpa'.symm.trans hra')
  calc
    S.card ≤ R.card := Finset.card_le_card_of_injective hf
    _ = (Finset.range G).card * ((Finset.range (T/G^2)).product (Finset.range (A/G))).card :=
      Finset.card_product _ _
    _ = (Finset.range G).card * ((Finset.range (T/G^2)).card * (Finset.range (A/G)).card) :=
      congrArg (fun z : ℕ => (Finset.range G).card*z) (Finset.card_product _ _)
    _ = G*(T/G^2)*(A/G) := by simp only [Finset.card_range]; ring

/-- Actual primitive Pell frames in a dyadic shared-divisor sector. -/
theorem primitive_shared_parameter_count (T A G : ℕ) (S : Finset (ℕ×ℕ))
    (hG : 0<G)
    (hs : ∀ p∈S, ∃ q B C D : ℕ, G≤q ∧ q<2*G ∧ 0<p.1 ∧ p.1≤T ∧
      0<p.2 ∧ p.2≤A ∧ Nat.Coprime q 6 ∧ q∣C ∧ q∣6*p.1 ∧ q∣p.2 ∧
      PrimitivePellFrame p.1 C B D ∧
      p.2*C=6*p.1*(B^2+12*p.1^2) ∧
      D^2=6*p.1*C+36*p.1^2+B^2+p.2) :
    S.card≤G*(T/G^2)*(A/G) := by
  apply shared_divisor_dyadic_count T A G S hG
  intro p hp
  obtain ⟨q,B,C,D,hg,hg2,hk,hkT,ha,haA,hq6,hqC,hqK,hqa,hprim,hA,hD⟩ := hs p hp
  exact ⟨q,hg,hg2,hk,hkT,ha,haA,
    primitive_shared_square q p.1 p.2 B C D hprim hq6 hqC hqK hqa hA hD,hqa⟩

/-- The Euler/Binet orbit cannot be eliminated by a large shared divisor:
every divisor common to g=2n and a=12(n²+3) divides 36. -/
theorem euler_shared_divisor_bounded (n q : ℤ)
    (hg : q∣2*n) (ha : q∣12*(n^2+3)) : q∣36 := by
  obtain ⟨v,hv⟩ := hg
  obtain ⟨w,hw⟩ := ha
  refine ⟨w-6*n*v,?_⟩
  linear_combination hw-6*n*hv

#print axioms corrected_pell
#print axioms shared_divisor_square
#print axioms primitive_frame_of_roots
#print axioms primitive_shared_norm_coprime
#print axioms primitive_shared_square
#print axioms shared_divisor_dyadic_count
#print axioms primitive_shared_parameter_count
#print axioms euler_shared_divisor_bounded
#print axioms dual_pell_frame
#print axioms cube_pell_parameters
#print axioms printed_equation_falsifier
#print axioms gcd_quotient_factor
#print axioms small_gcd_frame
#print axioms pack_bounds
#print axioms pack_inj
#print axioms small_gcd_parameter_count
#print axioms collision_parameter_count
#print axioms euler_seed_identity
#print axioms euler_seed_pell
#print axioms pell_transport

end Erdos1206.PellFrontier
