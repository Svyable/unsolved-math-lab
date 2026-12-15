# Stack 3: geometric occupancy and a sharper distinct construction

Certified parent #176 at 1ca9c81e4b231a5443592a0b09dfaece5c23ced5: [kernel receipt](https://github.com/Svyable/unsolved-math-lab/actions/runs/49156086755/job/151213845546). All 29 declarations and eight modules passed. Parent source is unchanged.

## Occupancy theorem

For two sorted offset triples in [0,H], H>=4, assume equal first moments, signed second-moment difference -2, and 64^3 times the oriented total shape loss < H^3. Then each offset x lies at distance < H/64 from its prescribed extremal center: (H/4,H/4,H) versus (0,3H/4,3H/4).

Integer proof: each upper-side label lies in {1,4} and each lower-side label in {0,3}, with |4x-label*H|<H/16. The squared approximation satisfies |2((4x)^2-label^2 H^2)|<=H^2. If I,J count the high labels, first moments force J=I+1, squared moments force I=1, hence J=2. Sorting forces the exact occupancy. These hypotheses cross from parent moment quantization and the slack identity whenever H^3>=32N+16H and the excess is sufficiently small. No limit API used.

## Refined family

For integer u>=0, H=16u²+56u+41 and N=128u^6+1344u^5+5672u^4+12264u³+14278u²+8470u+1999. The offset triples are

  (4u²+14u+9, 4u²+14u+11, H),
  (0, 12u²+40u+27, 12u²+44u+34).

They are six distinct, share first moments, differ in second moments by -2, and give equal translated cubes. Exact polynomial identity: H³-32N=2H²+39H-8. The former six-distinct family had quadratic coefficient 4; this one gives an unconditional integer upper-approximation target for coefficient 2, for arbitrary accuracy and arbitrarily large N. It does NOT establish optimality of 2.

Derived by requiring odd width and zero endpoint deviations, with scaled interior sums -2 and a fixed distinct pair on the first-quarter side. The integer second-moment equation then forces H=4b(b+1)-7, with b=2u+3.

Both additions await their own exact-head CI and priority review. AI-assisted; not a resolution of the original Erdős problem. No status inherited.
