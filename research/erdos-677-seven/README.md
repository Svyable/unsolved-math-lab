# Length seven: period-60 correction and modular-only obstruction

Index convention: n≥0, seven marks n+1,…,n+7, with m≥n+7 for separated windows.

## Exact written identity
Let P(n)=∏(n+i), M(n)=lcm(n+1,…,n+7), 1≤i≤7. For each prime p, write the valuation of P/M as the sum over e≥1 of max(0,# marks divisible by p^e−1). This follows by summing valuations over marks and subtracting their maximum. A divisor >6 cannot divide two different marks, so only 2,3,4,5 contribute. Thus P(n)=M(n)·occ(n), where occ is in SevenCorrection.lean. The closed form is 12 times the indicated factors for mod 4,3,5; period 60 follows. Lean candidate verifies the occupancy formula and the no-two-hits lemma, not yet the full product/lcm identity.

## Exact written falsifier of modular-only cuts
For **every** finite modulus Q≥1 and residues r,s mod 60 there exist arbitrarily large n≡r, m≡s mod 60 with m≥n+7 and M(n)≡M(m)≡0 mod Q. Proof: for every p^e||Q choose independently an index i∈{1,…,7} such that p^min(e,v_p(60)) divides r+i. Such an index exists because that prime power is at most 5 (or 1). The congruences n≡r (mod 60) and n≡−i (mod p^e) are compatible for all primes by generalized CRT. Their solutions form an unbounded arithmetic progression. Repeat for s, and take m sufficiently far along its progression. Each p^e divides some mark, hence Q divides each block LCM. The same construction also makes both products divisible by Q.

Therefore a cut using only equality modulo a fixed Q and these period-60 residues cannot rule out even one pair of residues, including after finite conjunction of moduli (combine by lcm). This does NOT rule out p-adic valuation constraints, descent, inequalities or actual equal LCM obstructions. No actual length-seven collision is claimed. The lemma hit_small is the finite ingredient; general CRT transport is written, not kernel checked.

Comparison: Julsgård's public manuscript https://aixiv.online/pdf/2612.03214 reports 22 remaining ratios and a finite bounded exclusion (not a general proof). No claim of priority or independent validation of that bound. Mixed 210 and 420 are non-target controls. Remaining flip: use exact separated-window equality to force stronger than congruence compatibility, e.g. a valuation/size conflict for a specific ratio; formalize product/lcm valuation transport.

CI status pending. No merge or external submission.
