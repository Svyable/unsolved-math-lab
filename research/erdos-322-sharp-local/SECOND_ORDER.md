# Stack 3 — exact local cube-width corrections

Certified parent #176: 1ca9c81e4b231a5443592a0b09dfaece5c23ced5 (29 declarations, eight modules exit 0). Replaces the pending asymptotic second-order draft and fixes the occupancy proof's final normalization (failed run 49157953172).

For N >= 10^18 every nontrivial collision of sorted triples in [N,N+H] obeys E=H³−32N >= 24H. If both triples strictly increase, E >= 2H²+11H+8. Both bounds attained for unbounded N; strict witnesses six-distinct.

Proof: leading bound forces H >= 1572865. If E >= 2H²+11H+8 both bounds follow. Otherwise H³<64N. Parent rigidity freezes first moments and orients second gap to -2; L=3(E−16H)<6H². Occupancy gives quarter labels (1,1,4) and (0,3,3), scaled distance < H/16. Positive integer endpoint deviations would each cost >=(5H/2)²>6H², so c=H,d=0.

Let t=2(a+b)−H, U=b−a, V=f−e. Then |16t|<H, U,V>=0. The moments give U²−V²=Ht−4. Expand:
E=16H+Ht²+2HU²+2HV²−2tU²+2tV²
 = 2H²t−Ht²+4HV²+8H+8t
 = −2H²t−Ht²+4HU²+24H+8t.
If t=0, E=24H+4HU²>=24H; U,V>0 would contradict V²−U²=4. If t>=1, H(t−1)(2H−t−1)>=0, giving E>=2H²+7H+8 and E>=2H²+11H+8 if V>=1. If t<=−1, H(−t−1)(2H+t−1)>=0 and 8t>=−H give E>=2H²+22H, or >=2H²+26H if U>=1.

Sharpness: certified repeated family H=4(u+2), E=24H. For m=2u+2, H=4m²+3, N=2m^6+(7m^4+m²)/2−1. Offsets (m²−m+1,m²+m+1,H) and (0,3m²+2,3m²+3) are six distinct and have equal translated cube sums. E=2H²+11H+8 exactly. First N=185,H=19. Integer polynomial version avoids division.

51-declaration Lean audit pending. Historical priority unverified; AI-assisted. Not resolution of global #322 or improvement of #1206's consecutive interval exponent. No merge or registry submission.
