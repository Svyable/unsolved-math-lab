# Comparable-scale ownership: unconditional escape and a carrier-packing barrier

2026-12-10. Follow-up to OWNERSHIP-ESCAPE-DICHOTOMY.md. Written combinatorial and conditional asymptotic arguments, exhaustive finite replay; scalar Lean candidate separately audited by CI. No improved bound, complete contradiction, or priority claim.

## 1. Exact finite theorem: eliminate the diffusion alternative

For a linear Sidon A in [0,N-1], take disjoint endpoint strips as in the earlier note. Shift offsets by 1/2 so they are strictly positive half-integers. Let L and R denote the shifted left and reflected right offsets, with l,r marks and n=l+r. Let I be the disjoint union of their internal positive difference sets, C=L+R the injective seam sumset, E=|C minus I|, and

    K = max_{h>0, side in {L,R}} |side intersect (h,2h]|.

The half-unit shift preserves I and makes C exactly the earlier 1+x+y. The earlier shell argument applies without change: if a seam sum is <=h both summands are <=h, and any two points of a single prefix [0,h] or shell (h,2h] have difference <=h. In particular

    2E >= K^2-(l-r)^2.

**New comparable-scale bound:**

    |I intersect C| <= 9 n K,
    E >= lr-9 n K.

Proof. Each matched distance has unique typed witnesses x>y from one endpoint side and u in L, v in R with x-y=u+v. Choose z=max(u,v), retaining its side (choose L on a tie), and w the other summand. Then x>z.

If x<4z, charge to the typed pair (x,z). For each fixed x, z lies in (x/4,x), covered by two shells (x/4,x/2], (x/2,x], each with <=K points from each side: at most 4K choices of typed z. Once x,z are fixed, y+w=x-z is fixed. If y,w come from different sides, their sum has at most one representation because the internal difference sets are disjoint. If from the same side, Sidon sum uniqueness gives at most two ordered representations (including the diagonal case). Thus this branch has <=8nK matches.

If x>=4z, then x>4z because both are half-integers with odd numerators. Since x-y=u+v<=2z, we have y>x/2. Charge to the internal pair (x,y); its difference determines the unique seam pair, so the charge is injective. At most K choices of y for each typed x. This branch has <=nK matches. Sum the bounds.

Combining the estimates gives the simple uniform inequality

    2738 E + 1369 (l-r)^2 >= (l+r)^2.                 (*)

Indeed write d=|l-r|, n=l+r. If K>=n/37, the shell bound gives E>=n²/2738-d²/2. Otherwise E>=lr-9n²/37=n²/148-d²/4, which is stronger. Equivalently n²=4lr+d². The standalone Lean file OwnershipEscapeScalar.lean formalizes only this last scalar step from the two stated inequalities, not the counting proof.

At Umaru saturation l,r=(1/sqrt(2)+o(1))N^(1/4); hence

    liminf E/sqrt(N) >= 1/1369.

So multiscale diffusion is NOT an escape from macroscopic ownership transport. A single shell of mass Theta(N^(1/4)) is not needed. This constant is deliberately conservative; optimization is not the purpose.

## 2. Attack the bulk horn: delocalized seam transport

Apply the all-short-distance occupation law and the boundary inverse as in OWNERSHIP-ESCAPE-DICHOTOMY.md. Let B=A minus the two shrinking endpoint clusters. All but o(sqrt(N)) escaped seam distances have a unique owner x<y both in B, with y-x<=2w_N+1=o(M). The endpoint proof from the earlier note excludes owners in every fixed boundary window and shared endpoint marks. Consequently at least (1/1369-o(1))sqrt(N) distinct doubled cyclic partners are forced beyond every fixed multiple of M by the four-mark involution. This is unconditional within the saturation hypothesis, without selecting a shell-concentrated subsequence.

There is a stronger spatial restriction. Using UNIFORM-BULK-INVERSE.md at b6074f82185e3af0d45b28dc0e923639f8b206b3 and the atom-free boundary limit of B, we have for every fixed R>0:

    sup over intervals J of length <=R M : |B intersect J| = O_R(N^(1/4)),
    sup over intervals J of length <=2w_N+1 : |B intersect J| = o(N^(1/4)).

For both statements, if a counterexample moving window exists, pass to a subsequence. Either its distance from both endpoints divided by M tends to infinity, in which case the uniform moving-window inverse gives the result (for a shrinking interval use its stated uniform discrepancy), or it stays in a bounded scaled boundary region. In the latter region the vague limit of B is atom-free and finite on compact intervals. Compactness of possible window locations and continuity from above of the limiting measure prove the shrinking-window estimate; bounded local masses prove the fixed-width estimate. If the interval extends beyond the physical support, intersect it with the support first.

Every escaped short owner incident to a mark in J of width R M has its two marks within distance 2w_N+1, so the number of such pairs is O_R(N^(1/4))*o(N^(1/4))=o(sqrt(N)), uniformly in the moving window. Thus **no fixed transition-scale window can absorb a positive fraction of the forced escaped ownership**. The number of distinct windows needed to cover all these pairs diverges. The number of distinct carrier marks is omega(N^(1/4)) by the uniform degree bound. This does not prove owners reach a fixed macroscopic fraction of N, or force a bad window: the bulk has order sqrt(N) marks in total.

## 3. New exact bridge: translation packing and seam carrier graph

Use the original unshifted physical endpoint marks a in E_L and b in E_R. For each seam distance d=N+a-b with unique owner x<y in B, the four-mark relation is

    x+a = y+b-N.

Define the two packing sets

    P_L = E_L+B,
    P_R = E_R+B-N.

Each is a disjoint union of translates of B: sum uniqueness follows from the linear Sidon property and disjoint endpoint and bulk sets. Thus |P_L|=l|B| and |P_R|=r|B|. The intersection is in exact bijection with seam distances owned by B. Conversely an intersection element gives x+a=y+b-N, whence y-x=N+a-b>0, and all four marks are distinct. It is necessarily an escaped distance. No multiplicities are lost. Therefore at saturation

    |P_L intersect P_R| >= (1/1369-o(1))sqrt(N).

Each collision uses a distinct residue sum in [0,N-2], because x+a=y+b-N lies there and linear sum uniqueness applies. This formulation turns the four-mark partner transport into an intersection of two disjoint-translate packings.

For a fixed endpoint a, the escaped owners indexed by a form a directed matching in the sense that no two share a lower owner and no two share an upper owner (a vertex may be upper of one and lower of another). Likewise for fixed b. For example, if two have a and the same upper owner y, then x1-b1=x2-b2 implies x1+b2=x2+b1, contradicting linear sum uniqueness unless the two are identical. The other three cases follow directly by equal sums or the same interchange. These restrictions are replayed on finite sets.

## 4. Bulk-horn limitation: pure capacity cannot finish

Do not infer a contradiction from the forced number of edges alone. At the level of abstract labeled graphs (forgetting arithmetic values), even all lr seam edges can be put on pairwise disjoint bulk vertices, since 2lr~sqrt(N)~|B|. If needed, take min(lr,floor(|B|/2)) edges, losing only o(sqrt(N)). Distribute this matching evenly over the order N/M transition-scale windows. Each has order N^(1/4) carrier marks, order N^(1/4) edges (o(sqrt(N))), and degree at most one. This satisfies the degree, endpoint-label matching and local delocalization capacity constraints above. It is not a Sidon construction or a realization of the numeric differences, but proves why those abstract graph constraints cannot alone force a bad window.

The remaining bulk-horn attack is therefore arithmetic: exploit the distinct difference requirement on the two disjoint-translate packings and their overlaps, simultaneously with the exact all-scale missing-distance law U(t-1)dt. One possible next target is a forbidden configuration among several overlap labels whose integer equalities force a repeated difference, rather than counting degrees alone. No such obstruction has yet been proved.

## 5. Replay and status

Run node research/sidon-three-defect/comparable-scale-ownership-replay.cjs. Exact finite replay executed on all Sidon subsets for 2<=N<=13: 2,034 sets, 10,735 strip cases, 1,374 matched-distance classifications (1,320 comparable, 54 large-internal), 158 carrier matching and sum collision witnesses. All checked. The scalar combination is implemented separately; the full combinatorial and limit proofs remain written and not Lean-certified. No final contradiction or new upper coefficient.
