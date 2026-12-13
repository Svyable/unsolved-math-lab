import FivePower
namespace Seven.Gap
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

private theorem err {x : Int} (hx : 1200 ≤ x) :
    13*x^5 ≤ x^7-F x ∧ x^7-F x ≤ 14*x^5 := by
  have h1 : 1200*x ≤ x^2 := by
    have := step (by omega) hx 1
    simpa [Int.pow_one] using this
  have h2 := step (by omega) hx 2
  have h3 := step (by omega) hx 3
  have h4 := step (by omega) hx 4
  simp only [Nat.reduceAdd] at h2 h3 h4
  rw [show x^7-F x=14*x^5-49*x^3+36*x by unfold F; grind]
  omega

theorem stripError {x y : Int} (hx : 1200 ≤ x) (hy : x < y) (hf : F y=5*F x) :
    0 < 5*x^7-y^7 ∧ 5*x^7-y^7 ≤ 70*x^5 := by
  have i := err hx
  have j := err (by omega : 1200 ≤ y)
  have hp : 0 < x^5 := Int.pow_pos (by omega)
  have hq : 0 < y^5 := Int.pow_pos (by omega)
  have hn : 10*y ≤ 13*x := by
    apply Classical.byContradiction
    intro h
    have e := monoPow (by omega : 0 ≤ 13*x) (by omega : 13*x ≤ 10*y) 7
    rw [Int.mul_pow, Int.mul_pow] at e
    have e1 := step (by omega) (by omega : 1200 ≤ y) 5
    have e2 := step (by omega) (by omega : 1200 ≤ y) 6
    simp only [Nat.reduceAdd] at e1 e2
    omega
  have e := monoPow (by omega : 0 ≤ 10*y) hn 5
  rw [Int.mul_pow, Int.mul_pow] at e
  omega

private theorem strip {x y c d l u J : Int} (hx : 1200 ≤ x) (hy : x < y) (hf : F y=5*F x)
    (hc : 0 < c) (hd : 0 < d) (h1 : 5*d^7 < c^7)
    (hl : 0 < l) (hlo : l ≤ x) (hhi : x ≤ u)
    (h2 : (c^7-5*d^7)*u*l + 70*d^7 ≤ J*d^6*l) :
    0 < c*x-d*y ∧ c*x-d*y ≤ J := by
  obtain ⟨e,f⟩ := stripError hx hy hf
  have hxp : 0 < x := by omega
  have a := Int.mul_pos (Int.pow_pos hd : 0 < d^7) e
  have b := Int.mul_pos (by omega : 0 < c^7-5*d^7) (Int.pow_pos hxp : 0 < x^7)
  have id : (c*x)^7-(d*y)^7=(c^7-5*d^7)*x^7+d^7*(5*x^7-y^7) := by grind
  have hh : d*y < c*x := by
    apply Classical.byContradiction
    intro h
    have := monoPow (Int.le_of_lt (Int.mul_pos hc hxp)) (Int.le_of_not_gt h : c*x ≤ d*y) 7
    omega
  have e1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hy) (Int.le_of_lt hd)
  have hdp := Int.mul_pos hd hxp
  have ha := Int.mul_le_mul_of_nonneg_left (monoPow (Int.le_of_lt hdp) e1 6)
    (by omega : 0 ≤ c*x-d*y)
  have hb := Int.mul_le_mul_of_nonneg_left (monoPow (by omega : 0 ≤ d*y) (Int.le_of_lt hh) 6)
    (Int.le_of_lt (Int.mul_pos hc hxp))
  rw [Int.sub_mul _ _ ((d*y)^6), show d*y*(d*y)^6=(d*y)^7 by grind] at ha
  rw [show c*x*(c*x)^6=(c*x)^7 by grind] at hb
  have he := Int.mul_le_mul_of_nonneg_left f (Int.pow_nonneg (Int.le_of_lt hd) : 0 ≤ d^7)
  have h3 : (c*x-d*y)*(d*x)^6 ≤ (c^7-5*d^7)*x^7+d^7*(70*x^5) := by omega
  have h4 : (c*x-d*y)*d^6*x ≤ (c^7-5*d^7)*x*x+70*d^7 := by
    apply Int.le_of_mul_le_mul_right _ (Int.pow_pos hxp : 0 < x^5)
    calc
      _ = (c*x-d*y)*(d*x)^6 := by grind
      _ ≤ _ := h3
      _ = _ := by grind
  have h5 := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_left hhi (by omega : 0 ≤ c^7-5*d^7)) (Int.le_of_lt hxp)
  have h6 := Int.mul_le_mul_of_nonneg_right
    (by omega : (c*x-d*y)*d^6*x ≤ (c^7-5*d^7)*u*x+70*d^7) (Int.le_of_lt hl)
  have h7 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hxp)
  have h8 := Int.mul_le_mul_of_nonneg_left hlo (by have := Int.pow_pos (m:=7) hd; omega : 0 ≤ 70*d^7)
  refine ⟨by omega, ?_⟩
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos (Int.mul_pos (Int.pow_pos hd : 0 < d^6) hl) hxp)
  grind

private def clearCell (c d r : Int) (j k : Nat) : Bool :=
  let x := (r*j)%d+d*k
  let y := (c*x-j)/d
  decide (x < 1200 ∨ F y ≠ 5*F x)

private def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

private theorem below {f : Nat → Bool} {n i : Nat} (h : allBelow f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases he : i=n
    · rw [he]; exact h.1
    · exact ih h.2 (by omega)

private theorem window {x y : Int} (hx : 1200 ≤ x) (hy : x < y) (hf : F y=5*F x)
    (c d r z l u : Int) (J K : Nat)
    (ok : 0 < c ∧ 0 < d ∧ 5*d^7 < c^7 ∧ 0 < l ∧ r*c=1+z*d ∧ u < (K:Int)*d ∧
      (c^7-5*d^7)*u*l+70*d^7 ≤ (J:Int)*d^6*l)
    (chk : allBelow (fun j => allBelow (clearCell c d r j) K) (J+1) = true)
    (hlo : l ≤ x) (hhi : x ≤ u) : False := by
  obtain ⟨hc,hd,h1,hl,hr,hk,h2⟩ := ok
  let j := c*x-d*y
  have hj : 0 < j ∧ j ≤ (J:Int) := strip hx hy hf hc hd h1 hl hlo hhi h2
  have hq := Int.ediv_lt_of_lt_mul hd (by omega : x < (K:Int)*d)
  have hp := Int.ediv_nonneg (by omega : 0 ≤ x) (Int.le_of_lt hd)
  have tmp : allBelow (clearCell c d r j.toNat) K = true := below (i:=j.toNat) chk (by omega)
  have he := below (i:=(x/d).toNat) tmp
    (by omega : (x/d).toNat < K)
  have hmod : (r*j)%d=x%d := by
    rw [show r*j=x+d*(z*x-r*y) by unfold j; grind,Int.add_mul_emod_self_left]
  simp only [clearCell, decide_eq_true_eq, Int.toNat_of_nonneg hp,
    Int.toNat_of_nonneg (Int.le_of_lt hj.1), hmod, Int.emod_add_mul_ediv] at he
  rw [show c*x-j=d*y by unfold j; omega, Int.mul_ediv_cancel_left _ (by omega)] at he
  exact he.elim (by omega) (fun h => h hf)

theorem farCenter {x y : Int} (hx : 1200 ≤ x) (hy : x < y) (hf : F y=5*F x) :
    100000000 < x := by
  have h2400 := Int.lt_of_not_ge (window hx hy hf 1962 1559 1412 1777 1200 2400 101 2 (by decide +kernel) (by decide +kernel) (by omega))
  have h4800 := Int.lt_of_not_ge (window hx hy hf 9625 7648 6089 7663 2400 4800 227 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h9600 := Int.lt_of_not_ge (window hx hy hf 9625 7648 6089 7663 4800 9600 119 2 (by decide +kernel) (by decide +kernel) (by omega))
  have h19200 := Int.lt_of_not_ge (window hx hy hf 9625 7648 6089 7663 9600 19200 70 3 (by decide +kernel) (by decide +kernel) (by omega))
  have h38400 := Int.lt_of_not_ge (window hx hy hf 55788 44329 36681 46163 19200 38400 180 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h76800 := Int.lt_of_not_ge (window hx hy hf 101951 81010 36681 46163 38400 76800 166 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h153600 := Int.lt_of_not_ge (window hx hy hf 148114 117691 36681 46163 76800 153600 108 2 (by decide +kernel) (by decide +kernel) (by omega))
  have h307200 := Int.lt_of_not_ge (window hx hy hf 148114 117691 36681 46163 153600 307200 54 3 (by decide +kernel) (by decide +kernel) (by omega))
  have h614400 := Int.lt_of_not_ge (window hx hy hf 148114 117691 36681 46163 307200 614400 28 6 (by decide +kernel) (by decide +kernel) (by omega))
  have h1228800 := Int.lt_of_not_ge (window hx hy hf 148114 117691 36681 46163 614400 1228800 14 11 (by decide +kernel) (by decide +kernel) (by omega))
  have h2457600 := Int.lt_of_not_ge (window hx hy hf 148114 117691 36681 46163 1228800 2457600 8 21 (by decide +kernel) (by decide +kernel) (by omega))
  have h4915200 := Int.lt_of_not_ge (window hx hy hf 148114 117691 36681 46163 2457600 4915200 6 42 (by decide +kernel) (by decide +kernel) (by omega))
  have h9830400 := Int.lt_of_not_ge (window hx hy hf 148114 117691 36681 46163 4915200 9830400 6 84 (by decide +kernel) (by decide +kernel) (by omega))
  have h19660800 := Int.lt_of_not_ge (window hx hy hf 98690087 78418887 78301196 98541973 9830400 19660800 565 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h39321600 := Int.lt_of_not_ge (window hx hy hf 98690087 78418887 78301196 98541973 19660800 39321600 293 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h78643200 := Int.lt_of_not_ge (window hx hy hf 197232060 156720083 78301196 98541973 39321600 78643200 303 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h157286400 := Int.lt_of_not_ge (window hx hy hf 295774033 235021279 78301196 98541973 78643200 157286400 253 1 (by decide +kernel) (by decide +kernel) (by omega))
  omega

theorem farther {x y : Int} (hx : 1200 ≤ x) (hy : x < y) (hf : F y=5*F x) :
    10^14 < x := by
  have hh := farCenter hx hy hf
  have h200000000 := Int.lt_of_not_ge (window hx hy hf 295774033 235021279 78301196 98541973 100000000 200000000 220 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h400000000 := Int.lt_of_not_ge (window hx hy hf 591399952 469924867 78301196 98541973 200000000 400000000 242 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h800000000 := Int.lt_of_not_ge (window hx hy hf 1281193763 1018033239 78301196 98541973 400000000 800000000 181 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h1600000000 := Int.lt_of_not_ge (window hx hy hf 1281193763 1018033239 78301196 98541973 800000000 1600000000 94 2 (by decide +kernel) (by decide +kernel) (by omega))
  have h3200000000 := Int.lt_of_not_ge (window hx hy hf 1281193763 1018033239 78301196 98541973 1600000000 3200000000 54 4 (by decide +kernel) (by decide +kernel) (by omega))
  have h6400000000 := Int.lt_of_not_ge (window hx hy hf 12910479603 10258633586 9240600347 11629285840 3200000000 6400000000 227 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h12800000000 := Int.lt_of_not_ge (window hx hy hf 12910479603 10258633586 9240600347 11629285840 6400000000 12800000000 116 2 (by decide +kernel) (by decide +kernel) (by omega))
  have h25600000000 := Int.lt_of_not_ge (window hx hy hf 12910479603 10258633586 9240600347 11629285840 12800000000 25600000000 64 3 (by decide +kernel) (by decide +kernel) (by omega))
  have h51200000000 := Int.lt_of_not_ge (window hx hy hf 12910479603 10258633586 9240600347 11629285840 25600000000 51200000000 43 5 (by decide +kernel) (by decide +kernel) (by omega))
  have h102400000000 := Int.lt_of_not_ge (window hx hy hf 127823602267 101568302621 91309669035 114913122664 51200000000 102400000000 151 2 (by decide +kernel) (by decide +kernel) (by omega))
  have h204800000000 := Int.lt_of_not_ge (window hx hy hf 370560327198 294446274277 192877971656 242736724931 102400000000 204800000000 215 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h409600000000 := Int.lt_of_not_ge (window hx hy hf 613297052129 487324245933 192877971656 242736724931 204800000000 409600000000 174 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h819200000000 := Int.lt_of_not_ge (window hx hy hf 613297052129 487324245933 192877971656 242736724931 409600000000 819200000000 97 2 (by decide +kernel) (by decide +kernel) (by omega))
  have h1638400000000 := Int.lt_of_not_ge (window hx hy hf 2695924933447 2142174955388 1654850709455 2082627881318 819200000000 1638400000000 204 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h3276800000000 := Int.lt_of_not_ge (window hx hy hf 4778552814765 3797025664843 1654850709455 2082627881318 1638400000000 3276800000000 192 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h6553600000000 := Int.lt_of_not_ge (window hx hy hf 8943808577401 7106727083753 1654850709455 2082627881318 3276800000000 6553600000000 165 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h13107200000000 := Int.lt_of_not_ge (window hx hy hf 19970245036120 15868304876961 8761577793208 11026436458719 6553600000000 13107200000000 175 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h26214400000000 := Int.lt_of_not_ge (window hx hy hf 19970245036120 15868304876961 8761577793208 11026436458719 13107200000000 26214400000000 96 2 (by decide +kernel) (by decide +kernel) (by omega))
  have h52428800000000 := Int.lt_of_not_ge (window hx hy hf 90907416603199 72234797301052 56366492424091 70937171567079 26214400000000 52428800000000 197 1 (by decide +kernel) (by decide +kernel) (by omega))
  have h104857600000000 := Int.lt_of_not_ge (window hx hy hf 90907416603199 72234797301052 56366492424091 70937171567079 52428800000000 104857600000000 105 2 (by decide +kernel) (by decide +kernel) (by omega))
  omega

#print axioms stripError
#print axioms farCenter
#print axioms farther
end Seven.Gap
