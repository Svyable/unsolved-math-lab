/-
  Cell 5 — residue/profile structure of the g = 1 Collatz frontier.
  Gap-sweep cell 5 of 5 (PP-0008 gap, NOT Principia).

  Source notes (Svyable/postprint PR #12, research/):
    * 6cce04f  arbitrary-climb coalescence (lemma A: g >= 2 meets (n-1)/2)
    * 723090f  one-halving collapse + bridge (the (1,1)-run formula, odd-h meeting,
               even-h exit, n = 123 mod 256 eliminated)
    * 531e519  homogeneous (r,1) collapse (valuation tree, (2,1)-chains)
    * 2161936  affine bridge bijection (z = 2 mod 3, y = 13 mod 18)
    * b2058e5  cylinder certificates (787 through depth 18)

  This file proves, in dependency-free core Lean 4 (v4.36.0, no Mathlib),
  the exact residue statements this cell pins:
    T1  g = 1 congruence (mod 4) on (r, u)
    T2  h = v2(3^(r-1) u - 1) >= 2 from g = 1 (mod-4 form)
    T3  climb formula: T^j(2^r u - 1) = 3^j 2^(r-j) u - 1  (j <= r)
    T4  (1,1)-block step: T^2(1 + 3 E w) = 1 + 9 (E/4) w  for 8 | E
    T5  n = 123 mod 256 eliminated: T^8(n) = 243 t + 118 < n
    T6  wedge identity + iff: the exact linear form deciding m < n

  No sorry / admit. Standard axioms only (see `#print axioms` at the end).
  The odd-h meeting identity T^(r+2k+4)(n) = T(m) is the next lemma for this
  cell (see CELL-5-SPEC.md §8); the run formula below is its main ingredient.
-/

/-- Shortcut Collatz map: odd n -> (3n+1)/2, even n -> n/2. -/
def T : Nat → Nat | n => if n % 2 = 1 then (3*n+1)/2 else n/2

/-- Iterate a function `k` times. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => f (iter f k x)

theorem iter_succ (f : Nat → Nat) (k x : Nat) : iter f (k+1) x = f (iter f k x) := rfl

theorem iter_zero (f : Nat → Nat) (x : Nat) : iter f 0 x = x := rfl

theorem T_odd (x : Nat) (h : x % 2 = 1) : T x = (3*x+1)/2 := by simp [T, h]

theorem T_even (x : Nat) (h : x % 2 = 0) : T x = x/2 := by simp [T, h]

/-- 3^(2k) = 1 mod 4. -/
theorem pow3_even (k : Nat) : 3^(2*k) % 4 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2*(k+1) = 2*k + 2 := by omega
    rw [e, Nat.pow_add, Nat.mul_mod, ih]

/-- 3^(2k+1) = 3 mod 4. -/
theorem pow3_odd (k : Nat) : 3^(2*k+1) % 4 = 3 := by
  have e : 2*k+1 = 2*k + 1 := by omega
  rw [e, Nat.pow_add, Nat.mul_mod, pow3_even k]

/-- T1. Exact g = 1 congruence: for u odd, (3^r u - 1) % 4 = 2 (i.e. v2 = 1)
    iff u = 3 mod 4 when r is even, and u = 1 mod 4 when r is odd. -/
theorem g1_congruence (r u : Nat) (hu : u % 2 = 1) :
    (3^r * u - 1) % 4 = 2 ↔ (r % 2 = 0 ∧ u % 4 = 3) ∨ (r % 2 = 1 ∧ u % 4 = 1) := by
  have hu0 : 0 < u := by omega
  have h30 : 0 < 3^r := Nat.pow_pos (by decide)
  have hpos : 1 ≤ 3^r * u := Nat.mul_pos h30 hu0
  -- (3^r * u) % 4, by cases on the parity of r (stated without if-then-else)
  have hmod_even : r % 2 = 0 → (3^r * u) % 4 = u % 4 := by
    intro hr
    have hr2 : r = 2 * (r/2) := by omega
    rw [hr2, Nat.mul_mod, pow3_even]
    simp
  have hmod_odd : r % 2 = 1 → (3^r * u) % 4 = (3 * (u % 4)) % 4 := by
    intro hr
    have hr2 : r = 2 * (r/2) + 1 := by omega
    rw [hr2, Nat.mul_mod, pow3_odd]
  constructor
  · intro h
    have h3u : (3^r * u) % 4 = 3 := by omega
    by_cases hr : r % 2 = 0
    · left; refine ⟨hr, ?_⟩
      rw [hmod_even hr] at h3u; omega
    · right; refine ⟨by omega, ?_⟩
      rw [hmod_odd (by omega)] at h3u; omega
  · intro h
    rcases h with ⟨hr, hum⟩ | ⟨hr, hum⟩
    · have h3u : (3^r * u) % 4 = 3 := by rw [hmod_even hr, hum]
      omega
    · have h3u : (3^r * u) % 4 = 3 := by rw [hmod_odd hr, hum]
      omega

/-- T2. From g = 1 (and r >= 2) the next valuation h satisfies 3^(r-1) u = 1 mod 4,
    i.e. (3^(r-1) u - 1) % 4 = 0, so h = v2(3^(r-1) u - 1) >= 2. -/
theorem h_mod4 (r u : Nat) (hr : 2 ≤ r) (hu : u % 2 = 1)
    (hg : (3^r * u - 1) % 4 = 2) : (3^(r-1) * u - 1) % 4 = 0 := by
  have hpos : 1 ≤ 3^(r-1) * u := by
    have h1 : 0 < 3^(r-1) := Nat.pow_pos (by decide)
    have h2 : 0 < u := by omega
    exact Nat.mul_pos h1 h2
  have h1 : (3^(r-1) * u) % 4 = 1 := by
    have h3u : (3^r * u) % 4 = 3 := by omega
    have e : 3^r = 3 * 3^(r-1) := by
      rw [show r = (r-1) + 1 from by omega, Nat.pow_add, Nat.pow_one]
      exact Nat.mul_comm _ _
    rw [e] at h3u
    -- (3 * (3^(r-1) * u)) % 4 = 3; write 3^(r-1)*u = 4q + s and case on s
    have hmod : (3 * (3^(r-1) * u)) % 4 = (3 * ((3^(r-1) * u) % 4)) % 4 := by
      rw [Nat.mul_mod]
    have e2 : 3 * 3^(r-1) * u = 3 * (3^(r-1) * u) := by ac_rfl
    rw [e2, hmod] at h3u
    omega
  omega

/-- T4. One (1,1) block, pre-combined form: the odd step then the halving. -/
theorem F_step (P : Nat) : T (T (1 + 24*P)) = 1 + 18*P := by
  have h1 : (1 + 24*P) % 2 = 1 := by omega
  have e1 : T (1 + 24*P) = 2 + 36*P := by simp [T, h1]; omega
  have h2 : (2 + 36*P) % 2 = 0 := by omega
  rw [e1]
  simp [T, h2]
  omega

/-- T4'. The same step in the form it is used: x = 1 + 3 E w with 8 | E. -/
theorem F_step_gen (E w : Nat) (hE : 8 ∣ E) :
    T (T (1 + 3*E*w)) = 1 + 9*(E/4)*w := by
  obtain ⟨E1, hE1⟩ := hE
  rw [hE1, show 3*(8*E1)*w = 24*(E1*w) from by ac_rfl,
    show (8*E1)/4 = 2*E1 from by omega, F_step]
  have h9 : 9*(2*E1)*w = 18*(E1*w) := by ac_rfl
  rw [h9]

/-- T5. n = 123 mod 256 is eliminated as a least origin: after two (2,1) blocks
    the endpoint z = 324 t + 157 satisfies z = 1 mod 4 and T^2(z) = 243 t + 118 < n. -/
theorem kill_123 (t : Nat) :
    iter T 8 (256*t+123) = 243*t+118 ∧ 243*t+118 < 256*t+123 := by
  have s1 : T (256*t+123) = 384*t+185 := by
    have h : (256*t+123) % 2 = 1 := by omega
    simp [T, h]; omega
  have s2 : T (384*t+185) = 576*t+278 := by
    have h : (384*t+185) % 2 = 1 := by omega
    simp [T, h]; omega
  have s3 : T (576*t+278) = 288*t+139 := by
    have h : (576*t+278) % 2 = 0 := by omega
    simp [T, h]; omega
  have s4 : T (288*t+139) = 432*t+209 := by
    have h : (288*t+139) % 2 = 1 := by omega
    simp [T, h]; omega
  have s5 : T (432*t+209) = 648*t+314 := by
    have h : (432*t+209) % 2 = 1 := by omega
    simp [T, h]; omega
  have s6 : T (648*t+314) = 324*t+157 := by
    have h : (648*t+314) % 2 = 0 := by omega
    simp [T, h]; omega
  have s7 : T (324*t+157) = 486*t+236 := by
    have h : (324*t+157) % 2 = 1 := by omega
    simp [T, h]; omega
  have s8 : T (486*t+236) = 243*t+118 := by
    have h : (486*t+236) % 2 = 0 := by omega
    simp [T, h]; omega
  have e : iter T 8 (256*t+123) = T (T (T (T (T (T (T (T (256*t+123)))))))) := by
    simp only [iter_succ, iter_zero]
  rw [e, s1, s2, s3, s4, s5, s6, s7, s8]
  exact ⟨rfl, by omega⟩

/-- T6. Wedge identity: with 3^(r-1) u = 2^h w + 1 (the exact form of the
    h-valuation), m = 3^(k+1) w and n = 2^r u - 1 satisfy the exact linear identity
    2^h * n + 3^(r+k) * u + 2^h = 2^h * m + 2^(r+h) * u + 3^(k+1),
    from which the sign of (2^(r+h) - 3^(r+k)) decides m < n uniformly over the class. -/
theorem wedge_identity (r h k u w : Nat) (hr : 1 ≤ r)
    (hw : 3^(r-1) * u = 2^h * w + 1) :
    2^h * (2^r * u - 1) + 3^(r+k) * u + 2^h
      = 2^h * (3^(k+1) * w) + 2^(r+h) * u + 3^(k+1) := by
  have e1 : 2^h * (2^r * u - 1) = 2^(r+h) * u - 2^h := by
    rw [Nat.mul_sub, Nat.mul_one]
    have hpow : 2^h * (2^r * u) = 2^(r+h) * u := by
      have ha : 2^h * (2^r * u) = (2^h * 2^r) * u := by ac_rfl
      rw [ha, ← Nat.pow_add, Nat.add_comm h r]
    rw [hpow]
  have e2 : 2^h * (3^(k+1) * w) = 3^(r+k) * u - 3^(k+1) := by
    have hw2 : 2^h * w = 3^(r-1) * u - 1 := by omega
    have hmul : 2^h * (3^(k+1) * w) = 3^(k+1) * (2^h * w) := by ac_rfl
    rw [hmul, hw2, Nat.mul_sub]
    have e3 : 3^(k+1) * (3^(r-1) * u) = 3^(r+k) * u := by
      have ex : k+1 + (r-1) = r+k := by omega
      have ha : 3^(k+1) * (3^(r-1) * u) = (3^(k+1) * 3^(r-1)) * u := by ac_rfl
      rw [ha, ← Nat.pow_add, ex]
    rw [e3, Nat.mul_one]
  -- side bounds so omega can discharge the truncated subtractions
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (fun h => by rw [h] at hw; simp at hw)
  have hge : 3^(k+1) ≤ 3^(r+k) * u := by
    have h1 : 1 ≤ 3^(r-1) * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu1
    calc 3^(k+1) = 3^(k+1) * 1 := (Nat.mul_one _).symm
      _ ≤ 3^(k+1) * (3^(r-1) * u) := Nat.mul_le_mul_left _ h1
      _ = 3^(r+k) * u := by
        have ex : k+1 + (r-1) = r+k := by omega
        have ha : 3^(k+1) * (3^(r-1) * u) = (3^(k+1) * 3^(r-1)) * u := by ac_rfl
        rw [ha, ← Nat.pow_add, ex]
  have hge2 : 2^h ≤ 2^(r+h) * u := by
    have h1 : 1 ≤ 2^r * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu1
    have hpow : 2^(r+h) * u = 2^h * (2^r * u) := by
      have ha : 2^(r+h) * u = (2^r * 2^h) * u := by
        rw [← Nat.pow_add, Nat.add_comm r h]
      rw [ha]
      ac_rfl
    rw [hpow]
    exact Nat.le_mul_of_pos_right (2^h) (Nat.mul_pos (Nat.pow_pos (by decide)) hu1)
  omega

/-- T6'. The comparison form: m < n iff the leading coefficients compare so.
    (No truncated subtraction in the statement: both sides are honest sums.) -/
theorem wedge_iff (r h k u w : Nat) (hr : 1 ≤ r)
    (hw : 3^(r-1) * u = 2^h * w + 1) :
    3^(k+1) * w < 2^r * u - 1 ↔ 3^(r+k) * u + 2^h < 2^(r+h) * u + 3^(k+1) := by
  have hid := wedge_identity r h k u w hr hw
  have h2h : 0 < 2^h := Nat.pow_pos (by decide)
  have hmul : 2^h * (3^(k+1) * w) < 2^h * (2^r * u - 1) ↔ 3^(k+1) * w < 2^r * u - 1 :=
    Nat.mul_lt_mul_left h2h
  rw [← hmul]
  omega

/-- T3. Climb formula: the first j <= r iterates are odd steps. -/
theorem climb_formula (r u : Nat) (hu : u % 2 = 1) : ∀ j, j ≤ r →
    iter T j (2^r * u - 1) = 3^j * 2^(r - j) * u - 1 := by
  intro j
  induction j with
  | zero => intro _; rw [iter_zero]; simp
  | succ j ih =>
    intro hj
    have hj' : j ≤ r := by omega
    have ih' := ih hj'
    have hu0 : 0 < u := by omega
    -- 2^(r-j) is even, with quotient c = 2^(r-j-1)
    have key : 2 * 2^(r-j-1) = 2^(r-j) := by
      have h1 : 2 * 2^(r-j-1) = 2^(r-j-1+1) :=
        (Nat.mul_comm 2 (2^(r-j-1))).trans (Nat.pow_succ 2 (r-j-1)).symm
      have h2 : r-j-1+1 = r-j := by omega
      rw [h2] at h1
      exact h1
    have hdvd : 2 ∣ 2^(r-j) := ⟨2^(r-j-1), key.symm⟩
    obtain ⟨c, hc⟩ := hdvd
    have hc2 : c = 2^(r-j-1) := by
      have h2c : 2 * c = 2 * 2^(r-j-1) := by rw [← hc]; exact key.symm
      exact Nat.mul_left_cancel (by decide : 0 < 2) h2c
    have h3j : (0:Nat) < 3^j := Nat.pow_pos (by decide)
    have hcpos : 0 < c := by
      have hpos : (0:Nat) < 2^(r-j) := Nat.pow_pos (by decide)
      omega
    have hP : 1 ≤ 3^j * c * u := Nat.mul_pos (Nat.mul_pos h3j hcpos) hu0
    have hXP : 3^j * 2^(r-j) * u = 2 * (3^j * c * u) := by rw [hc]; ac_rfl
    have hodd : (3^j * 2^(r-j) * u - 1) % 2 = 1 := by omega
    have hRHS : 3^(j+1) * 2^(r-(j+1)) * u = 3 * (3^j * c * u) := by
      rw [show r-(j+1) = r-j-1 from by omega, Nat.pow_succ, hc2]
      ac_rfl
    rw [iter_succ, ih', T_odd _ hodd, hRHS]
    omega

/-- T7. The (1,1)-run formula (723090fa §1): after j blocks from
    x0 = 1 + 3*2^(h-1)*w, the point is 1 + 3^(j+1)*2^(h-1-2j)*w.
    (No hypothesis on w's parity or h >= 2 is needed: the run's legality is
    exactly 2j+2 <= h, i.e. the power of two in y_j - 1 stays >= 1.) -/
theorem run_formula (h w : Nat) : ∀ j, 2*j+2 ≤ h →
    iter T (2*j) (1 + 3*2^(h-1)*w) = 1 + 3^(j+1)*2^(h-1-2*j)*w := by
  intro j
  induction j with
  | zero => intro _; rw [iter_zero]; simp
  | succ j ih =>
    intro hj
    have ih' := ih (by omega : 2*j+2 ≤ h)
    have hstep : iter T (2*(j+1)) (1 + 3*2^(h-1)*w)
        = T (T (iter T (2*j) (1 + 3*2^(h-1)*w))) := by
      rw [show 2*(j+1) = (2*j+1)+1 from by omega, iter_succ, iter_succ]
    rw [hstep, ih']
    -- 8 | 2^(h-1-2j) since h-1-2j >= 3
    have h8 : 8 ∣ 2^(h-1-2*j) := by
      refine ⟨2^(h-4-2*j), ?_⟩
      have e : h-1-2*j = 3 + (h-4-2*j) := by omega
      rw [e, Nat.pow_add]
    -- E/4 = 2^(h-3-2j)
    have h4 : 2^(h-1-2*j) = 4 * 2^(h-3-2*j) := by
      have e : h-1-2*j = 2 + (h-3-2*j) := by omega
      rw [e, Nat.pow_add]
    have hE4 : 2^(h-1-2*j)/4 = 2^(h-3-2*j) := by omega
    -- put y_j in F_step_gen form
    have harg : 3^(j+1)*2^(h-1-2*j)*w = 3*(2^(h-1-2*j))*(3^j*w) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [harg, F_step_gen _ _ h8, hE4]
    have hfin : 9*(2^(h-3-2*j))*(3^j*w) = 3^(j+2)*2^(h-1-2*(j+1))*w := by
      have e : h-1-2*(j+1) = h-3-2*j := by omega
      have e3 : 3^(j+2) = 9 * 3^j := by
        rw [Nat.pow_add, show (3:Nat)^2 = 9 from rfl]
        exact Nat.mul_comm _ _
      rw [e, e3]
      ac_rfl
    rw [hfin]

#print axioms g1_congruence
#print axioms h_mod4
#print axioms F_step
#print axioms F_step_gen
#print axioms kill_123
#print axioms wedge_identity
#print axioms wedge_iff
#print axioms climb_formula
#print axioms run_formula
