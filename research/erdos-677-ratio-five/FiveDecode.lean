import FiveRounding
import FiveSpacing
namespace Seven.Gap
set_option maxHeartbeats 5000000

/-- Binary search using the initial interval length as fuel. Only the
visited branch is evaluated. The Boolean tests use exact integers. -/
def seek (f : Nat → Bool) (lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel+1 =>
    if hi ≤ lo+1 then lo else
    let m := (lo+hi)/2
    if f m then seek f m hi fuel else seek f lo m fuel

private theorem find_cut (f : Nat → Bool) (r : Nat) (hf : ∀ i, f i = true ↔ i ≤ r)
    (lo hi fuel : Nat) (hl : lo ≤ r) (hh : r < hi) (hb : hi ≤ lo+fuel) :
    seek f lo hi fuel = r := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel ih =>
    rw [seek]
    split
    · omega
    · dsimp only
      split
      · rename_i h
        exact ih _ _ ((hf _).mp h) hh (by omega)
      · rename_i h
        rw [hf] at h
        exact ih _ _ hl (by omega) (by omega)

def root (a b : Int) (k : Nat) : Nat :=
  seek (fun i => decide ((i:Int)^k*b ≤ a)) 0 (a.toNat+1) (a.toNat+1)

theorem root_eq {a b r : Int} {k : Nat} (hk : 0 < k) (hb : 0 < b) (hr : 0 ≤ r)
    (hl : r^k*b ≤ a) (hh : a < (r+1)^k*b) : (root a b k : Int) = r := by
  have hrk : r ≤ r^k := by
    by_cases hs : 1 < r
    · by_cases h : k=1
      · rw [h, Int.pow_one]; exact Int.le_refl _
      · have := Int.pow_lt_pow_of_lt hs (by omega : 1 < k)
        rw [Int.pow_one] at this
        omega
    · have hc : r=0 ∨ r=1 := by omega
      rcases hc with rfl|rfl
      · exact Int.pow_nonneg (by decide)
      · rw [Int.one_pow]; exact Int.le_refl _
  have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ b) (Int.pow_nonneg hr : 0 ≤ r^k)
  rw [Int.mul_one] at h1
  unfold root
  rw [find_cut _ r.toNat _ _ _ _ (by omega) (by omega) (by omega)]
  · omega
  · intro i
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      apply Classical.byContradiction
      intro hne
      have hq := Int.mul_le_mul_of_nonneg_right (monoPow (by omega : 0 ≤ r+1)
        (by omega : r+1 ≤ (i:Int)) k) (by omega : 0 ≤ b)
      omega
    · intro h
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
        (monoPow (by omega : 0 ≤ (i:Int)) (by omega : (i:Int) ≤ r) k) (by omega)) hl

def numerator (q : Nat) := root (25*(q:Int)^7) 1 7

def scale (q : Nat) : Nat :=
  let p := numerator q
  root (42*A q p 5) (A q p 7) 2 + 1

/-- Given just q, recover both original starts if they exist. -/
def decode (q : Nat) : Nat × Nat :=
  let g := scale q
  (root ((g:Int)*q+4) 1 2 - 4, root ((g:Int)*numerator q+4) 1 2 - 4)

def denominator (n m : Nat) := (Z (X n) / (common n m:Int)).toNat

theorem recover {g q p : Int} (hg : 0 < g) (h : Point (g*q) (g*p)) :
    (numerator q.toNat : Int) = p ∧ (scale q.toNat : Int) = g := by
  have hs := h.large
  have ht := h.gt
  have hq : 0 ≤ q := by
    apply Int.le_of_mul_le_mul_left _ hg
    rw [Int.mul_zero]
    omega
  have hp : 0 ≤ p := by
    apply Int.le_of_mul_le_mul_left _ hg
    rw [Int.mul_zero]
    omega
  obtain ⟨e,f,j,k⟩ := round hg h
  have en : (numerator q.toNat : Int) = p := by
    unfold numerator
    rw [Int.toNat_of_nonneg hq]
    apply root_eq (by decide) (by decide) hp
    · rw [Int.mul_one]; omega
    · rw [Int.mul_one]; exact f
  refine ⟨en, ?_⟩
  simp only [scale, Int.natCast_add, Int.natCast_one, en, Int.toNat_of_nonneg hq]
  have ha : 0 < A q p 7 := by unfold A; omega
  rw [root_eq (by decide) ha (by omega : 0 ≤ g-1) (Int.le_of_lt j)
    (by rw [show g-1+1=g by omega]; exact k)]
  omega

private theorem back (n : Nat) : root (Z (X n)+4) 1 2 - 4 = n := by
  have hn : 0 ≤ X n := by unfold X; omega
  have e : (root (Z (X n)+4) 1 2 : Int) = X n := by
    apply root_eq (by decide) (by decide) hn
    · rw [Int.mul_one]; unfold Z; omega
    · rw [Int.mul_one, show (X n+1)^2=(X n)^2+2*X n+1 by grind]
      unfold Z
      omega
  unfold X at e ⊢
  omega

theorem reconstruction {n m : Nat} (h : Five n m) :
    decode (denominator n m) = (n,m) ∧ scale (denominator n m) = common n m := by
  have ha := (extract h).1
  let g : Int := common n m
  have hg : 0 < g := by
    have := ha.large
    have hp := Int.gcd_pos_of_ne_zero_left (Z (X m)) (by omega : Z (X n) ≠ 0)
    unfold g common
    omega
  have he : g*(Z (X n)/g) = Z (X n) := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left ..)
  have hf : g*(Z (X m)/g) = Z (X m) := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_right ..)
  have hq : 0 ≤ Z (X n)/g := Int.ediv_nonneg (by have := ha.large; omega) (by omega)
  have hb : Point (g*(Z (X n)/g)) (g*(Z (X m)/g)) := by rw [he,hf]; exact ha
  obtain ⟨hp,hs⟩ := recover hg hb
  change (numerator (denominator n m) : Int) = _ at hp
  change (scale (denominator n m) : Int) = g at hs
  have hqd : (denominator n m : Int) = Z (X n)/g := Int.toNat_of_nonneg hq
  refine ⟨?_, Int.ofNat_inj.mp hs⟩
  simp only [decode, hs, hp, hqd, he, hf, back]

theorem unique_denominator {n m k l : Nat} (a : Five n m) (b : Five k l)
    (eq : denominator n m = denominator k l) : n=k ∧ m=l := by
  have ha := (reconstruction a).1
  rw [eq, (reconstruction b).1] at ha
  exact ⟨(congrArg Prod.fst ha).symm, (congrArg Prod.snd ha).symm⟩

#print axioms root_eq
#print axioms recover
#print axioms reconstruction
#print axioms unique_denominator
end Seven.Gap
