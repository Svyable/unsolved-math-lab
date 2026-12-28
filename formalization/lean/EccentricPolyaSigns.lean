import EccentricPolyaMiller
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace EccentricPolya.Miller

def cur (e : Edge) : ℝ := (e.x:ℝ) - e.y
def prev (e : Edge) : ℝ := (e.u:ℝ) - e.v
def slope (p m : Nat) (x y : ℝ) := (m:ℝ)*x - 2*p*y

def side (positive : Prop) (x : ℝ) : Prop :=
  (positive → 0 < x) ∧ (¬positive → x < 0)

theorem side_add {P : Prop} {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : side P x) (hy : side P y) : side P (a*x + b*y) :=
  ⟨fun h => add_pos (mul_pos ha (hx.1 h)) (mul_pos hb (hy.1 h)),
   fun h => add_neg (mul_neg_of_pos_of_neg ha (hx.2 h)) (mul_neg_of_pos_of_neg hb (hy.2 h))⟩

theorem side_ne {P : Prop} {x : ℝ} (h : side P x) : x ≠ 0 := by
  by_cases hp : P
  · exact (h.1 hp).ne'
  · exact (h.2 hp).ne

theorem natSigns {p m t : Nat} {e : Edge} (eq : test p m e = t) (nz : t ≠ 0) :
    t ≤ 4 ∧ (if t ≤ 2 then e.y < e.x else e.x < e.y) ∧
      (if t = 1 ∨ t = 3 then m*e.y+2*p*e.u < m*e.x+2*p*e.v
       else m*e.x+2*p*e.v < m*e.y+2*p*e.u) := by
  unfold test at eq
  dsimp only at eq
  repeat' split at eq
  all_goals split <;> split <;> omega

theorem edgeSigns {p m t : Nat} {e : Edge} (eq : test p m e = t) (nz : t ≠ 0) :
    t ≤ 4 ∧ side (t ≤ 2) (cur e) ∧
    side (t = 1 ∨ t = 3) (slope p m (cur e) (prev e)) := by
  obtain ⟨ht,hx,hd⟩ := natSigns eq nz
  refine ⟨ht, ⟨?_,?_⟩, ?_, ?_⟩
  · intro h
    rw [if_pos h] at hx
    unfold cur
    exact sub_pos.mpr (by exact_mod_cast hx)
  · intro h
    rw [if_neg h] at hx
    unfold cur
    exact sub_neg.mpr (by exact_mod_cast hx)
  · intro h
    rw [if_pos h] at hd
    have hh : (m:ℝ)*e.y+2*p*e.u < (m:ℝ)*e.x+2*p*e.v := by exact_mod_cast hd
    unfold slope cur prev
    linarith only [hh]
  · intro h
    rw [if_neg h] at hd
    have hh : (m:ℝ)*e.x+2*p*e.v < (m:ℝ)*e.y+2*p*e.u := by exact_mod_cast hd
    unfold slope cur prev
    linarith only [hh]

def word (x y : ℝ) : Nat :=
  if 0 < x then (if 0 < y then 1 else 2) else (if 0 < y then 3 else 4)

theorem word_eq {x y : ℝ} {t : Nat} (ht : t ≤ 4) (nz : t ≠ 0)
    (hx : side (t ≤ 2) x) (hy : side (t = 1 ∨ t = 3) y) :
    word x y = t := by
  have ex : 0 < x ↔ t ≤ 2 := ⟨fun h => by
    by_contra hh
    exact (not_lt_of_ge h.le) (hx.2 hh), hx.1⟩
  have ey : 0 < y ↔ t = 1 ∨ t = 3 := ⟨fun h => by
    by_contra hh
    exact (not_lt_of_ge h.le) (hy.2 hh), hy.1⟩
  simp only [word, ex, ey]
  split <;> split <;> omega

def tally (p : Nat) (W : Nat → ℝ) : Nat → Nat
  | 0 => 1
  | i+1 => tally p W i + bonus (i+1)
      (word (W (i+1)) (slope p (i+1) (W (i+1)) (W (i+2)))) (decide (0 < W (i+2)))

def Clear (p : Nat) (W : Nat → ℝ) (n : Nat) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → W j ≠ 0 ∧ slope p j (W j) (W (j+1)) ≠ 0

def Rec (p : Nat) (W : Nat → ℝ) (n : Nat) : Prop :=
  ∀ i, i < n → W i = (q:ℝ)*(((i+1:Nat):ℝ)*W (i+1) - p*W (i+2))

theorem next_eq (p m : Nat) (e : Edge) :
    cur (next p m e) = (q:ℝ)*((m:ℝ)*cur e - p*prev e) := by
  simp only [next, cur, prev, Nat.cast_mul, Nat.cast_add]
  ring

theorem downSound {p n z : Nat} {W : Nat → ℝ} {a b : ℝ} {e f : Edge} {pos : Bool}
    (ha : 0 < a) (hb : 0 < b) (recW : Rec p W n)
    (x : W n = a*cur e+b*cur f) (y : W (n+1) = a*prev e+b*prev f)
    (ps : pos = decide (0 < W (n+1))) (ok : 0 < down p n e f pos z) :
    Clear p W n ∧ down p n e f pos z + 1 = z + tally p W n := by
  induction n generalizing e f pos z with
  | zero =>
    exact ⟨fun j hj hj' => by omega, rfl⟩
  | succ i ih =>
    simp only [down] at ok ⊢
    split at ok
    · omega
    rename_i h
    rw [if_neg h]
    have nz : test p (i+1) e ≠ 0 := fun hz => h (Or.inl hz)
    have same : test p (i+1) f = test p (i+1) e := by
      exact (not_not.mp (fun hn => h (Or.inr hn))).symm
    obtain ⟨ht,ex,ed⟩ := edgeSigns (e:=e) (p:=p) (m:=i+1) rfl nz
    obtain ⟨_,fx,fd⟩ := edgeSigns same nz
    have sx := side_add ha hb ex fx
    rw [← x] at sx
    have sd := side_add ha hb ed fd
    have de : slope p (i+1) (W (i+1)) (W (i+2)) =
        a*slope p (i+1) (cur e) (prev e)+b*slope p (i+1) (cur f) (prev f) := by
      rw [x,y]
      unfold slope
      ring
    rw [← de] at sd
    have step : W i = a*cur (next p (i+1) e) + b*cur (next p (i+1) f) := by
      rw [recW i (by omega), x,y,next_eq,next_eq]
      ring
    have sgn : decide (test p (i+1) e ≤ 2) = decide (0 < W (i+1)) := by
      by_cases hpos : test p (i+1) e ≤ 2
      · simp [hpos, sx.1 hpos]
      · simp [hpos, not_lt_of_ge (sx.2 hpos).le]
    obtain ⟨clear,eq⟩ := ih (fun j hj => recW j (by omega)) step x sgn ok
    constructor
    · intro j hj hu
      by_cases hj' : j = i+1
      · subst j
        exact ⟨side_ne sx,side_ne sd⟩
      · exact clear j hj (by omega)
    · rw [tally,word_eq ht nz sx sd,← ps]
      omega

/-- External analytic law. The top two values lie in the open cone
spanned by the two integer rays. No computed sign or count is assumed. -/
def DiskLaw (F : Nat → Nat) : Prop :=
  ∀ p n : Nat, 0 < p → 0 < n → 4*p < q*(n+1)*(n+1) →
    ∃ (W : Nat → ℝ) (a b : ℝ), 0 < a ∧ 0 < b ∧ Rec p W n ∧
      W n = a*cur ⟨q*(n+1),0,2,0⟩ + b*cur ⟨2*q*(n+1),0,2,0⟩ ∧
      W (n+1) = a*2+b*2 ∧ (Clear p W n → F p = tally p W n)

theorem readSound {F : Nat → Nat} (law : DiskLaw F) (p M : Nat)
    (ok : 0 < read p M) : F p = read p M := by
  cases M with
  | zero => simp [read] at ok
  | succ n =>
    unfold read at ok ⊢
    split at ok
    case isFalse => omega
    rename_i h
    rw [if_pos h]
    obtain ⟨W,a,b,ha,hb,recW,x,y,finish⟩ := law p n h.1 (by omega) h.2.2
    have hp : 0 < W (n+1) := by rw [y]; positivity
    have yy : W (n+1) = a*prev ⟨q*(n+1),0,2,0⟩ + b*prev ⟨2*q*(n+1),0,2,0⟩ := by
      simpa [prev] using y
    simp only [Nat.add_sub_cancel] at ok ⊢
    obtain ⟨clear,eq⟩ := downSound ha hb recW x yy
      (show true = decide (0 < W (n+1)) by simp [hp]) ok
    rw [finish clear]
    omega

end EccentricPolya.Miller
#print axioms EccentricPolya.Miller.readSound
