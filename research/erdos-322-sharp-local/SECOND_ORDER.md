# Sharp second-order threshold for distinct triple cube collisions

Target: `distinct_cube_second_order_threshold`. A separate exact integer theorem for the sharp coefficient 2 of (H³−32N)/H², not the original global Erdős #322 problem.

## Statement
For every positive integer k, there is M such that every N>=M and every H admitting a collision between two different strictly increasing integer triples in [N,N+H] satisfies k(H³−32N)>=(2k−1)H². Conversely for every k>0 and B>=0, there are N>B,H>0 and six distinct witnesses with k(H³−32N)<=(2k+1)H². The lower class even permits shared bases between the two triples; the upper uses six distinct bases.

## Backward proof
Let D=H³−32N. If D>=2H² the lower is immediate. Otherwise for H>=4 we have H³<64N, so certified stack #176 freezes the first moment and orients the second gap to −2. Its exact loss L=3(D−16H) is <6H². For H>=1572865, 64³ L<H³, and the occupancy argument gives the quarter labels (1,1,4) versus (0,3,3), scaled distance <H/16.

The terminal terms (H−c)(4c−H)² and d(4d−3H)² would each cost >6H² if their integer linear factor were positive: their squared factors are at least (5H/2)². Thus c=H,d=0.

Put p=4a−H,q=4b−H,r=4e−3H,s=4f−3H and S=p²+q²+r²+s². All four interior weights are at least H/2. Hence HS<=2L<12H² and S<12H. If H>=12k², then all four scaled offsets obey |kp|<H etc., so their weights are at least (3k−1)H/(4k).

By equal first moments, T=p+q=r+s is even. If T=0 then the second-moment equation becomes (f−e)²−(b−a)²=4, impossible for two positive integer gaps: a difference of one yields odd difference of squares; a difference of at least two yields at least eight. Thus |T|>=2.

The second moment equation is p²+q²−r²−s²=4HT−32, so S>=8H−32. Therefore
4kL >= (3k−1)HS >= (3k−1)H(8H−32).
Using L=3(D−16H) and k,H>0 gives kD>=(2k−1)H².

To turn the width cutoff into a uniform base cutoff, take T0=1572865+12k², M=T0³+110656. The certified first-order bound implies 32N<=H³ and hence H>=T0.

Upper bound is the new six-distinct polynomial family with exact D=2H²+39H−8. Choose its parameter u=39k+B.

All statements unconditional in ordinary mathematics; candidate Lean implementation requires independent kernel verification at exact head. No historical priority established. AI-assisted. The two previous certified heads remain untouched.
