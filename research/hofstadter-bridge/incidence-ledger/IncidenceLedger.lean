/-
  Hofstadter Reflect (Sven, Dec 23, 2026): the incidence ledger spine
  extracted from Erdős 460 / 650 / 539.

  Exact label: THEOREM (Lean, core-only) — certified classical
  bookkeeping interface; clone-plan only across Erdős 460/650/539.
  No novelty, bridge, mechanism, or domain progress is claimed for the
  ledger itself, and no proof status is
  transferred to or from any Erdős lane: the clone inherits the proof
  plan, never the proof status.  What this file certifies is only the
  shared accounting skeleton:

    * `ledger_balance`            -- charge counted by bins = by tokens
    * `averaging_exists_cheap_bin`-- total ≤ k·n  ⇒  some bin load ≤ k
                                     (the 460 dyadic-averaging reading)
    * `overflow_exists_hot_bin`   -- k·n < total  ⇒  some bin load > k
                                     (the 650 cap/elimination reading)
    * `token_cap_bounds_total`    -- each token ≤ c  ⇒  total ≤ c·m
    * `forced_token_expansion`    -- hot bins + token cap ⇒ a·n < c·m
                                     (the 539 distinct-cofactor reading)
    * `private_ink_length_le`     -- token cap 1 ⇒ incidences ≤ tokens

  The mathematics in each lane is the cap/total estimate that feeds
  these hypotheses; that estimate is *owed* in each lane's own closure
  and is not proved here.  Shared premise is accounting; shared
  explanation requires the exact bridge lemma (a cap proof transported
  between lanes), which this file does not claim.
-/

namespace HofstadterIncidence

/-- Sum of `f` over `0, …, n-1`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Total weight of an incidence list. -/
def wsum : List (Nat × Nat) → ((Nat × Nat) → Nat) → Nat
  | [], _ => 0
  | p :: ps, w => w p + wsum ps w

/-- Weighted load of bin `b` (first coordinate). -/
def countFstW : List (Nat × Nat) → ((Nat × Nat) → Nat) → Nat → Nat
  | [], _, _ => 0
  | p :: ps, w, b => (if p.1 = b then w p else 0) + countFstW ps w b

/-- Weighted load of token `t` (second coordinate). -/
def countSndW : List (Nat × Nat) → ((Nat × Nat) → Nat) → Nat → Nat
  | [], _, _ => 0
  | p :: ps, w, t => (if p.2 = t then w p else 0) + countSndW ps w t

theorem sumRange_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hn := h n (Nat.lt_succ_self n)
      simp only [sumRange]
      omega

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange]; omega

theorem sumRange_zero (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange]; omega

/-- A single incidence charges exactly one bin. -/
theorem sumRange_indicator {a n w : Nat} (ha : a < n) :
    sumRange (fun b => if a = b then w else 0) n = w := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [sumRange]
      by_cases han : a = n
      · have hz : sumRange (fun b => if a = b then w else 0) n = 0 := by
          have hcong : sumRange (fun b => if a = b then w else 0) n
              = sumRange (fun _ => 0) n := by
            apply sumRange_congr
            intro i hi
            have : ¬ a = i := by omega
            simp [this]
          rw [hcong, sumRange_zero]
        rw [hz]
        simp [han]
      · have ha' : a < n := by omega
        have ih' := ih ha'
        simp [han, ih']

theorem sumRange_countFstW {L : List (Nat × Nat)} {w : (Nat × Nat) → Nat}
    {n : Nat} (h : ∀ p ∈ L, p.1 < n) :
    sumRange (countFstW L w) n = wsum L w := by
  induction L with
  | nil =>
      have : sumRange (countFstW [] w) n = sumRange (fun _ => 0) n :=
        sumRange_congr (fun i _ => rfl)
      rw [this, sumRange_zero]; rfl
  | cons p ps ih =>
      have hp : p.1 < n := h p (List.mem_cons_self)
      have ih' := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
      have hsplit : sumRange (countFstW (p :: ps) w) n
          = sumRange (fun b => (if p.1 = b then w p else 0)
              + countFstW ps w b) n :=
        sumRange_congr (fun i _ => rfl)
      rw [hsplit, sumRange_add, sumRange_indicator hp, ih']
      rfl

theorem sumRange_countSndW {L : List (Nat × Nat)} {w : (Nat × Nat) → Nat}
    {m : Nat} (h : ∀ p ∈ L, p.2 < m) :
    sumRange (countSndW L w) m = wsum L w := by
  induction L with
  | nil =>
      have : sumRange (countSndW [] w) m = sumRange (fun _ => 0) m :=
        sumRange_congr (fun i _ => rfl)
      rw [this, sumRange_zero]; rfl
  | cons p ps ih =>
      have hp : p.2 < m := h p (List.mem_cons_self)
      have ih' := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
      have hsplit : sumRange (countSndW (p :: ps) w) m
          = sumRange (fun t => (if p.2 = t then w p else 0)
              + countSndW ps w t) m :=
        sumRange_congr (fun i _ => rfl)
      rw [hsplit, sumRange_add, sumRange_indicator hp, ih']
      rfl

/-- **Ledger balance.** Charge counted by bins equals charge counted by
tokens.  This is the whole shared premise: accounting, not explanation. -/
theorem ledger_balance {L : List (Nat × Nat)} {w : (Nat × Nat) → Nat}
    {n m : Nat} (h1 : ∀ p ∈ L, p.1 < n) (h2 : ∀ p ∈ L, p.2 < m) :
    sumRange (countFstW L w) n = sumRange (countSndW L w) m := by
  rw [sumRange_countFstW h1, sumRange_countSndW h2]

theorem exists_le_of_sumRange_le {f : Nat → Nat} {n k : Nat}
    (hn : 0 < n) (h : sumRange f n ≤ k * n) :
    ∃ b, b < n ∧ f b ≤ k := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hfn : f n ≤ k
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
      · cases Nat.eq_zero_or_pos n with
        | inl h0 =>
            subst h0
            simp only [sumRange] at h
            omega
        | inr hn' =>
            have hsum : sumRange f n ≤ k * n := by
              have hmul : k * (n + 1) = k * n + k := Nat.mul_succ k n
              simp only [sumRange] at h
              omega
            obtain ⟨b, hb, hfb⟩ := ih hn' hsum
            exact ⟨b, Nat.lt_succ_of_lt hb, hfb⟩

theorem exists_gt_of_sumRange_gt {f : Nat → Nat} {n k : Nat}
    (h : k * n < sumRange f n) :
    ∃ b, b < n ∧ k < f b := by
  induction n with
  | zero => simp only [sumRange] at h; omega
  | succ n ih =>
      by_cases hfn : k < f n
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
      · have hsum : k * n < sumRange f n := by
          have hmul : k * (n + 1) = k * n + k := Nat.mul_succ k n
          simp only [sumRange] at h
          omega
        obtain ⟨b, hb, hfb⟩ := ih hsum
        exact ⟨b, Nat.lt_succ_of_lt hb, hfb⟩

theorem sumRange_le_of_forall_le {f : Nat → Nat} {n k : Nat}
    (h : ∀ b, b < n → f b ≤ k) : sumRange f n ≤ k * n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
      have ih' := ih (fun b hb => h b (Nat.lt_succ_of_lt hb))
      have hn := h n (Nat.lt_succ_self n)
      have hmul : k * (n + 1) = k * n + k := Nat.mul_succ k n
      simp only [sumRange]
      omega

/-- **Averaging reading (460).** If the total charge over `n` bins is at
most `k·n`, some bin is cheap.  In 460: bins are the integers of a dyadic
shell, charge is the proper-only reciprocal sum, `k = 84`; the owed
hypothesis there is the mean-42 total bound, proved in that lane. -/
theorem averaging_exists_cheap_bin {L : List (Nat × Nat)}
    {w : (Nat × Nat) → Nat} {n k : Nat} (hn : 0 < n)
    (h1 : ∀ p ∈ L, p.1 < n) (htot : wsum L w ≤ k * n) :
    ∃ b, b < n ∧ countFstW L w b ≤ k := by
  apply exists_le_of_sumRange_le hn
  rw [sumRange_countFstW h1]
  exact htot

/-- **Overflow reading (650).** If the total charge exceeds `k·n`, some
bin breaks the cap `k`.  Contrapositively, a per-bin cap bounds the
total.  In 650: bins are outside marks, the cap is per-mark one-type
threaded steps ≤ 2 (written only); the owed hypotheses are the slot
classification (claims 1–3), the mirror, and the pair ledger.
Aggregate overflow is sufficient for impossibility, not necessary:
exactness needs a Hall-subset-indexed ledger, not just totals. -/
theorem overflow_exists_hot_bin {L : List (Nat × Nat)}
    {w : (Nat × Nat) → Nat} {n k : Nat}
    (h1 : ∀ p ∈ L, p.1 < n) (htot : k * n < wsum L w) :
    ∃ b, b < n ∧ k < countFstW L w b := by
  apply exists_gt_of_sumRange_gt
  rw [sumRange_countFstW h1]
  exact htot

/-- **Token-cap reading (539).** If every token carries charge at most
`c`, the total is at most `c·m`.  In 539: tokens are cofactors
`a / gcd(a,b)`, but there is no per-token cap (q = 1 absorbs ~n²/2
pairs in the 2^k chain) — the naive cap clone is already dead there;
the surviving form is pair-encoding injectivity plus exponent-vector
entropy/fan weighting, owed in that lane, not this accounting step. -/
theorem token_cap_bounds_total {L : List (Nat × Nat)}
    {w : (Nat × Nat) → Nat} {m c : Nat}
    (h2 : ∀ p ∈ L, p.2 < m)
    (hcap : ∀ t, t < m → countSndW L w t ≤ c) :
    wsum L w ≤ c * m := by
  rw [← sumRange_countSndW h2]
  exact sumRange_le_of_forall_le hcap

/-- **Forced expansion.** Hot bins on one side and a token cap on the
other force the token side to be large: `a·n < c·m`.  This is the shape
of every "many distinct tokens" lower bound in the three lanes; the
content is always in proving the two hypotheses. -/
theorem forced_token_expansion {L : List (Nat × Nat)}
    {w : (Nat × Nat) → Nat} {n m a c : Nat}
    (h2 : ∀ p ∈ L, p.2 < m)
    (hcap : ∀ t, t < m → countSndW L w t ≤ c)
    (hhot : a * n < wsum L w) :
    a * n < c * m :=
  Nat.lt_of_lt_of_le hhot (token_cap_bounds_total h2 hcap)

/-- Unweighted total is the incidence count. -/
theorem wsum_one (L : List (Nat × Nat)) :
    wsum L (fun _ => 1) = L.length := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp only [wsum, List.length_cons]; omega

/-- **Private ink.** If every token is used at most once, there are at
least as many tokens as incidences.  Exceptional objects pay for their
own removal from a limited resource. -/
theorem private_ink_length_le {L : List (Nat × Nat)} {m : Nat}
    (h2 : ∀ p ∈ L, p.2 < m)
    (hcap : ∀ t, t < m → countSndW L (fun _ => 1) t ≤ 1) :
    L.length ≤ m := by
  have h := token_cap_bounds_total h2 hcap
  rw [wsum_one] at h
  simpa using h

/-- Boundary sharpness of averaging: the cheap bin cannot in general be
improved below `k` (every bin load exactly `k` attains equality), and
overflow is strict.  Stated as the two falsifier guards the checker
also tests computationally. -/
theorem averaging_boundary {f : Nat → Nat} {n k : Nat}
    (h : ∀ b, b < n → f b = k) : sumRange f n = k * n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
      have ih' := ih (fun b hb => h b (Nat.lt_succ_of_lt hb))
      have hn := h n (Nat.lt_succ_self n)
      have hmul : k * (n + 1) = k * n + k := Nat.mul_succ k n
      simp only [sumRange]
      omega

end HofstadterIncidence

#print axioms HofstadterIncidence.ledger_balance
#print axioms HofstadterIncidence.averaging_exists_cheap_bin
#print axioms HofstadterIncidence.overflow_exists_hot_bin
#print axioms HofstadterIncidence.token_cap_bounds_total
#print axioms HofstadterIncidence.forced_token_expansion
#print axioms HofstadterIncidence.private_ink_length_le
#print axioms HofstadterIncidence.averaging_boundary
