/- Elementary core-only proof. No Mathlib or added axioms. -/
namespace Erdos677

private theorem gcd_product_identity (a b c : Nat) :
    Nat.gcd a c * Nat.gcd b c =
      Nat.gcd (a * b) (c * Nat.gcd (Nat.gcd a b) c) := by
  calc
    Nat.gcd a c * Nat.gcd b c =
        Nat.gcd (a * Nat.gcd b c) (c * Nat.gcd b c) :=
      (Nat.gcd_mul_right a (Nat.gcd b c) c).symm
    _ = Nat.gcd (Nat.gcd (a * b) (a * c)) (Nat.gcd (c * b) (c * c)) := by
      rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
    _ = Nat.gcd (a * b) (Nat.gcd (Nat.gcd (a * c) (c * b)) (c * c)) := by
      rw [Nat.gcd_assoc, Nat.gcd_assoc]
    _ = _ := by
      rw [Nat.mul_comm c b, Nat.gcd_mul_right, Nat.gcd_mul_right,
        Nat.mul_comm (Nat.gcd (Nat.gcd a b) c) c]

private theorem gcd_absorb_quotient (g c l : Nat) (hc : 0 < c) (hg : g ∣ l) :
    Nat.gcd ((g / Nat.gcd g c) * l) c = Nat.gcd l c := by
  let d := Nat.gcd g c
  have hdc : d ∣ c := Nat.gcd_dvd_right g c
  have hdl : d ∣ l := Nat.dvd_trans (Nat.gcd_dvd_left g c) hg
  have hl : l = d * (l / d) := by
    rw [Nat.mul_comm d _, Nat.div_mul_cancel hdl]
  have hce : c = d * (c / d) := by
    rw [Nat.mul_comm d _, Nat.div_mul_cancel hdc]
  have hcop : Nat.gcd (g / d) (c / d) = 1 :=
    Nat.gcd_div_gcd_div_gcd_of_pos_right hc
  calc
    Nat.gcd ((g / d) * l) c =
        Nat.gcd ((g / d) * (d * (l / d))) (d * (c / d)) :=
      (congrArg (fun x => Nat.gcd ((g / d) * x) c) hl).trans
        (congrArg (fun y => Nat.gcd ((g / d) * (d * (l / d))) y) hce)
    _ = Nat.gcd (d * ((g / d) * (l / d))) (d * (c / d)) := by
      congr 1
      ac_rfl
    _ = d * Nat.gcd ((g / d) * (l / d)) (c / d) := Nat.gcd_mul_left _ _ _
    _ = d * Nat.gcd (l / d) (c / d) := by
      rw [Nat.gcd_mul_right_left_of_gcd_eq_one hcop]
    _ = Nat.gcd (d * (l / d)) (d * (c / d)) := (Nat.gcd_mul_left _ _ _).symm
    _ = Nat.gcd l c := by rw [← hl, ← hce]

/-- Distributivity, proved using only gcd arithmetic and coprime quotients. -/
theorem gcd_lcm_distrib (a b c : Nat) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  by_cases hc : c = 0
  · subst c
    simp
  have hcpos : 0 < c := by omega
  let g := Nat.gcd a b
  let l := Nat.lcm a b
  let d := Nat.gcd g c
  have hdp : 0 < d := Nat.gcd_pos_of_pos_right g hcpos
  have hgd : g = d * (g / d) := by
    rw [Nat.mul_comm d _, Nat.div_mul_cancel (Nat.gcd_dvd_left g c)]
  have hgl : g ∣ l := Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)
  have hmul : g * l = a * b := Nat.gcd_mul_lcm a b
  have hprod : Nat.gcd a c * Nat.gcd b c = d * Nat.gcd l c := by
    calc
      Nat.gcd a c * Nat.gcd b c = Nat.gcd (a * b) (c * d) :=
        gcd_product_identity a b c
      _ = Nat.gcd (g * l) (c * d) := by rw [hmul]
      _ = Nat.gcd (d * ((g / d) * l)) (d * c) := by
        have hleft : g * l = d * ((g / d) * l) := by
          calc
            g * l = (d * (g / d)) * l := congrArg (fun x => x * l) hgd
            _ = _ := by ac_rfl
        rw [hleft, Nat.mul_comm c d]
      _ = d * Nat.gcd ((g / d) * l) c := Nat.gcd_mul_left _ _ _
      _ = d * Nat.gcd l c := by rw [gcd_absorb_quotient g c l hcpos hgl]
  have hsmall : Nat.gcd (Nat.gcd a c) (Nat.gcd b c) = d := by
    change Nat.gcd (Nat.gcd a c) (Nat.gcd b c) = Nat.gcd (Nat.gcd a b) c
    rw [Nat.gcd_assoc, Nat.gcd_gcd_self_right_right, ← Nat.gcd_assoc]
  have heq : d * Nat.lcm (Nat.gcd a c) (Nat.gcd b c) = d * Nat.gcd l c := by
    calc
      _ = Nat.gcd (Nat.gcd a c) (Nat.gcd b c) *
          Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by rw [hsmall]
      _ = Nat.gcd a c * Nat.gcd b c := Nat.gcd_mul_lcm _ _
      _ = _ := hprod
  exact (Nat.eq_of_mul_eq_mul_left hdp heq).symm

#print axioms gcd_lcm_distrib

end Erdos677
