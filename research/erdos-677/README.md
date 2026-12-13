# Erdős #677 — 100 attacks, executed ranked

**Verdict: no win yet.** No certified disjoint collision, no proof none exists.
Exact FC statement (research open): ∀ m n k, k>0 → m ≥ n+k →
lcmInterval m k ≠ lcmInterval n k. n=0 allowed, d=m−n=k allowed.
First open length k=7 (k≤6 external claims, not redone as original).
The new [period-60 reduction](SEVEN-PERIOD.md) formalizes the actual
product/LCM correction and reduces collisions to the 22 exact ratio tails.
Its exact-head workflow, not this README, records build and axiom status.
A source for the external 14/5 method threshold is now pinned in
[prior-art.md](prior-art.md); it is not an effective cutoff or a Lean input.

## What shipped

- **Lean core PURE** `BlockLcm.lean` core-only v4.35.0-rc2 exit 0,
  axioms [propext, Quot.sound], zero sorry: blockLcm_eq_iff_gcd —
  equality iff every site gcd(site, other block)=site both directions;
  disjointCollision_iff separates disjointness from equality.
- **Exact checker** `checker.py`: direct / bulk-gcd / site-gcd /
  prime-power routes agree both directions or raise; first missing
  maximal prime power each direction; controls reject overlapping
  equal, one-way divisibility, split-owner, unequal-length equality.
  Certificate {length,start,gap}.
- **Search exact bounded**: no disjoint collision both starts
  [0,10^7), k=7..12. Fingerprint mod 2^61−1 grouping + exact recompute,
  no false negatives among searched starts. Bounded only — timeout/bound
  is neither proof nor evidence unbounded. Gap-band filter survivors
  k=7..12 gaps≤64 starts<2·10^6: only starts ≤4 pass prime-power bound.
- **Math proved here** `math-attacks.md`: transport q∣d+s, q≤d+k−1,
  L∣lcm(d−k+1..d+k−1); displacement packets Ls∣d+s charging + ceiling;
  two-sided gcd divisibility; defect identity, Dk∣(k−1)!, period Qk,
  period-aligned kill Qk∣d, mod-d/mod-k cancellations; collision-free
  strip Thm5; CRT/S-unit wall; 11 false/plausible statements killed
  (monotonicity, diagonal transport, canonical packets, Dk mod k, …).
- **Prior art** `prior-art.md`: Danesh–Bianchetti three-site reduction
  (≥3 active sites + moved packet remains), k=5/6 claim status,
  #678/#961 bridges, 22 defect ratios recomputed exact.
- **Ledger** `attacks-ledger.csv`: 100 attacks — 17 PROVED, 20 DONE,
  15 PARTIAL, 3 EXTERNAL, 3 KILLED, 42 OPEN. Killed mechanisms tracked
  separately from tested instances.

## Narrowest open lemma / flip

L7: no m≥n+7 with lcm(n+1..n+7)=lcm(m+1..m+7), equivalently none of
22 carry-compatible aP7(m)=bP7(n), ab∣60, m>35, n≥7, d>7, m<5n.
Proving L7 = first new length, not #677 solve. One certified collision
any k≥7 disproves FC outright. Remaining regime after strip:
d≫k m^{k/(2k−1)}, Qk∤d, Dk increasing, both blocks shift-smooth,
≥3 active sites, moved transport packet.

Labels: conditional/bounded/computational never dressed as resolution.
No Palomar/upstream/external action.
