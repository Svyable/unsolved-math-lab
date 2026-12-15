import FiveReverse
import FiveStrip
namespace Seven.Gap
set_option maxHeartbeats 6000000

private theorem descend {q g d R : Int} (hq : 0 < q) (h : q ≤ 10000000*g)
    (e : g^2*q ≤ 2200*d) (hr : 0 < R) (bound : 10000000^2*(2200*d) < R^3) :
    q ≤ R := by
  have hh := monoPow (Int.le_of_lt hq) h 2
  rw [Int.mul_pow] at hh
  have h3 := Int.mul_le_mul_of_nonneg_right hh (Int.le_of_lt hq)
  rw [show q^2*q=q^3 by grind, Int.mul_assoc] at h3
  have ht := Int.mul_le_mul_of_nonneg_left e (by decide : (0:Int) ≤ 10000000^2)
  apply Classical.byContradiction
  intro hn
  have := monoPow (Int.le_of_lt hr) (by omega : R ≤ q) 3
  omega

private theorem impossible {x q p g : Int} (hx : 100000000 < x) (hq : 0 < q)
    (hg : 0 < g) (h : Point (g*q) (g*p)) (hs : g*q=Z x)
    (ha : 0 < A q p 7) (he : g^2*A q p 7 ≤ 1100*q^5)
    (hl : q ≤ 3000*x) : False := by
  unfold Z at hs
  have hp : q ≤ p := Int.le_of_mul_le_mul_left (Int.le_of_lt h.gt) hg
  have hxx := monoPow (by decide : (0:Int) ≤ 100000000) (Int.le_of_lt hx) 2
  have hh := monoPow (Int.le_of_lt hq) hl 2
  rw [Int.mul_pow, Int.pow_succ, Int.pow_one] at hh
  have hd : q ≤ 10000000*g := by
    apply Int.le_of_mul_le_mul_right _ hq
    rw [Int.mul_assoc]
    omega
  have hr := reverseHeight hg h (by omega)
  have hb := monoPow (Int.le_of_lt hq) hd 7
  rw [Int.mul_pow] at hb
  have h6 : 0 < q^6 := Int.pow_pos hq
  have h138 : q ≤ 10^138 := by
    apply Int.le_of_mul_le_mul_right _ (Int.pow_pos hq : 0 < q^6)
    rw [show q*q^6=q^7 by grind]
    omega
  have cap138 := cap hq hp hg ha he (by decide : (0:Int)<672253201275120729882325820884777758490964433207028188267374115328977808575811573946839667057961781773898071497327497144418672782122493215403)
    (by decide : (0:Int)<424450611391689365763868769859029099243008734482527070945742317182130795366217551201185798961691385177213172926237589721764080128538687100281) h138 (by decide +kernel) (by decide +kernel)
  have h54 := descend hq hd cap138 (by decide : (0:Int)<10^54) (by decide +kernel)
  have cap54 := cap hq hp hg ha he (by decide : (0:Int)<448796546837485950154169548143228254404382402097874846767)
    (by decide : (0:Int)<283363423683706211298242849697309558940172420421461090726) h54 (by decide +kernel) (by decide +kernel)
  have h26 := descend hq hd cap54 (by decide : (0:Int)<10^26) (by decide +kernel)
  have cap26 := cap hq hp hg ha he (by decide : (0:Int)<3814265527636254838471255236)
    (by decide : (0:Int)<2408270175797776452382176373) h26 (by decide +kernel) (by decide +kernel)
  have h16 := descend hq hd cap26 (by decide : (0:Int)<10^16) (by decide +kernel)
  have cap16 := cap hq hp hg ha he (by decide : (0:Int)<556801623652813027)
    (by decide : (0:Int)<351556212949295297) h16 (by decide +kernel) (by decide +kernel)
  have h13 := descend hq hd cap16 (by decide : (0:Int)<10^13) (by decide +kernel)
  have cap13 := cap hq hp hg ha he (by decide : (0:Int)<3912266024731214)
    (by decide : (0:Int)<2470146223140869) h13 (by decide +kernel) (by decide +kernel)
  have h12 := descend hq hd cap13 (by decide : (0:Int)<10^12) (by decide +kernel)
  have cap12 := cap hq hp hg ha he (by decide : (0:Int)<1280825384968795)
    (by decide : (0:Int)<808693981233289) h12 (by decide +kernel) (by decide +kernel)
  have lower := monoPow (by decide : (0:Int) ≤ 9000000000000000)
    (by omega : 9000000000000000 ≤ g*q) 2
  have upper := Int.mul_le_mul_of_nonneg_right cap12 (Int.le_of_lt hq)
  rw [show g^2*q*q=(g*q)^2 by grind] at upper
  omega

/-- Two positions, even at their individual tangent caps, cannot carry q. -/
theorem wide {n m : Nat} (c : Five n m) :
    3000*X n < (denominator n m : Int) := by
  obtain ⟨hf,hx,hy,_⟩ := collisionData c
  have h := (hit_iff (denominator n m)).mpr ⟨n,m,c,rfl⟩
  obtain ⟨hq,_,ha,he⟩ := necessary h
  obtain ⟨hs,ht⟩ := factorZ c
  have hg : 0 < (scale (denominator n m):Int) := by
    simp only [scale, Int.natCast_add, Int.natCast_one]
    omega
  apply Int.lt_of_not_ge
  exact impossible (farCenter hx hy hf) (by omega) hg
    (by rw [hs,ht]; exact (extract c).1) hs ha he

#print axioms wide
end Seven.Gap
