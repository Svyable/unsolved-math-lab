# Singer middle: short-hole stability and transport rigidity

Independent continuation of PR #33, pinned at 147a120a01679996538e5c8450d4043b6def7fdf. The macroscopic endpoint insertion obstruction is the starting point, not a result claimed here. Written elementary proofs and finite exact replay only; no Lean certification, priority claim, or improved general Erdős #30 bound.

## 1. Why deletion count alone cannot force short holes

Let D be a perfect cyclic difference set of m marks in Z/v, v=m(m-1)+1. For every nonzero t, |D intersect (D+t)|=1 by the unique directed difference t. Thus any distinct translation deletes m-1 marks relative to D while preserving the perfect cyclic difference spectrum.

For each cut c let W_c(h) be the number of unique shorter arcs of lengths d=1,...,h crossing the cut, where h<=(v-1)/2. Its linear readout is ordinary Sidon; the missing positive distances up to h are exactly W_c(h). The length-d arc has exactly d crossing cuts. Therefore

    sum_c W_c(h)=h(h+1)/2.

Take H0 to be the largest power of two <=v^(3/4), for sufficiently large v that H0<=(v-1)/2, and write J=log2 H0. For Q(c)=sum_{j=0}^J W_c(2^j)/2^j, the mean is (2H0+J)/(2v). Even excluding c=0, some cut c satisfies Q(c)<=(2H0+J)/(2(v-1)). Monotonicity and the next dyadic scale give W_c(h)<=2h Q(c) for all 1<=h<=H0. Thus the single translated core A=D-c has |D minus A|=m-1 and simultaneously

    holes_A(h) <= h(2H0+J)/(v-1)=o(m) for every h=o(v^(3/4)).

The proposed implication from macroscopic deletion alone to Omega(m) holes at an intermediate microscopic scale is false. At fixed h comparable to v^(3/4), this estimate only gives O(m), not o(m). At h comparable to v the hole count is not the intended microscopic target. This counterexample lacks the two saturated endpoint clusters and does not refute the implication with those hypotheses.

More fundamentally, an arbitrary Sidon A of size K=m+O(sqrt(m)) has average intersection with D+t equal to Km/v=1+o(1). Some reference translate therefore has intersection at most O(1). Allowing arbitrary macroscopic replacement without a lower bound on retained structure gives no additional restriction on A. A successful Singer-specific stability theorem must constrain the geometry of the replacement, not merely its cardinality.

## 2. The middle must have vanishing normalized variance

Assume v tends to infinity, N=v, and A is ordinary Sidon in [0,v-1] with

    |A|=m+(gamma+o(1))sqrt(m), gamma=2sqrt(2)/3.

Assume the two endpoint clusters L,R given by the boundary-renewal inverse theorem in the common parent research (BOUNDARY-RENEWAL-INVERSE.md): each has (1/sqrt(2)+o(1))sqrt(m) points in its respective endpoint strip of width s=o(m^(3/2)). Set M=A minus (L union R), K=|M|. In particular

    K=m-(alpha+o(1))sqrt(m), alpha=sqrt(2)/3.

For a linear H-window let Y(t)=|M intersect [t,t+H-1]|, t=1-H,...,v-1. For an arbitrary admissible sequence max(m,s)=o(H), H=o(m^(3/2)), Sidon gives

    sum_t Y(t)^2
      = KH+2 sum_{d in Delta(M), d<H}(H-d)
      <= H^2+(K-1)H-2 sum_{d in F}(H-d)_+,

where F=Delta(L) disjoint-union Delta(R) is disjoint from Delta(M), by Sidon. Here |F|=(1/2+o(1))m and every d in F is <=s=o(H), hence sum Y^2<=H^2+o(mH).

The companion BULK-CLUSTER-BUDGET.md implies that every ordinary interval of width o(m^(3/2)) has o(sqrt(m)) points of M, uniformly over positions: otherwise select a third disjoint cluster of epsilon sqrt(m) points on a subsequence, contradicting the joint budget exhausted by L and R. For a cyclic interval split it into at most two ordinary intervals; the same conclusion holds. For completeness the budget follows from the preceding energy upper bound with a further cluster C removed, using the lower bound (K-|C|)^2 G^2/(v+G-1) by Cauchy-Schwarz at a width G much larger than all three diameters and m, but o(m^(3/2)). If |C|=epsilon sqrt(m)+O(1), the extra internal difference contribution is (epsilon^2+o(1))mG, while the initial endpoint contribution already cancels the diagonal mG. The lower bound is G^2+o(mG), giving a contradiction.

Let X_M(c,H) be cyclic occupancy. For c in [v-H+1,v-1] the cyclic window joins the two linear windows at c and c-v. Thus

    sum_c X_M(c,H)^2
       = sum_t Y(t)^2 + 2 sum_{c=v-H+1}^{v-1} Y(c)Y(c-v).

Each boundary count is o(sqrt(m)) uniformly by the microscopic cluster budget; the correction is o(mH). Since sum X_M=KH, the exact centered energy satisfies

    0 <= V_M(H):=sum_c (X_M(c,H)-KH/v)^2
      <= H^2+o(mH)-K^2 H^2/v = o(mH).

Indeed K^2/v=1+O(m^(-1/2)) and H=o(m^(3/2)). This is a variance conclusion for every admissible intermediate scale, not just a count of missing differences. It uses the actual endpoint profile and size, not any assumed existence of such sets or any condition on D.

In contrast every perfect D has V_D(H)=(m-1)H(1-H/v)=(1+o(1))mH. Writing Z_S=X_S-|S|H/v, the signed edit discrepancy necessarily has

    ||Z_M-Z_D||_2^2=(1+o(1))mH,
    <Z_M-Z_D,Z_D>=-(1+o(1))mH.

Both follow from the norm bounds and Cauchy-Schwarz. Thus the middle edits must cancel the original core's fluctuations, not just supply enough total new short distances.

## 3. Finite displacement lemma

Let B' subset D be bijectively matched to M' subset Z/v with cyclic displacement at most the integer delta, 0<=delta<=(v-1)/2. No Sidon hypothesis on M' is needed for this lemma. Put l=2delta+1. For any 1<=H<=v, if a matched point changes membership of a cyclic window [c,c+H-1], its source must be within cyclic distance delta of at least one of the two boundary positions c,c+H (take the shortest path of length <=delta; a membership change crosses a boundary). Thus

    |X_M'(c,H)-X_B'(c,H)|
      <= X_D(c-delta,l)+X_D(c+H-delta,l).

Square, apply (a+b)^2<=2(a^2+b^2), and sum over c. The exact perfect-core second moment is ml+l(l-1), by counting ordered distinct pairs of offsets in a window. Therefore

    ||X_M'-X_B'||_2^2 <= 4[ml+l(l-1)].                 (1)

The centered difference equals the uncentered one because the matched subsets have equal sizes. This estimate does not depend on the number of moved marks or the matching algorithm.

## 4. Consequence: a necessary nonlocal transport budget

Return to the hypotheses of section 2. Consider ANY partial bijection from D to M with displacement at most delta=o(m^(5/4)). Choose H with

    max(m,s,delta,delta^2/m)=o(H), H=o(m^(3/2)),

possible by the assumptions (round to positive integers). Then (1) is o(mH).

Let u=|M minus M'|. If u/sqrt(m) is unbounded the asserted lower bound is automatic along that subsequence, so to prove it suffice to treat u=O(sqrt(m)). Put U=M minus M', P=D minus B'. Then |P|=m-K+u=(alpha+o(1))sqrt(m)+u. The centered occupancy of P has norm at most |P| sqrt(H), by triangle inequality applied to centered single-point indicators whose individual norms are sqrt(H(1-H/v)).

For U, uniform microscopic sparsity of M gives sup_c X_U(c,H)=o(sqrt(m)), and sum_c X_U(c,H)=uH. Hence

    ||Z_U||_2^2 <= sum_c X_U(c,H)^2 <= sup_c X_U(c,H) uH=o(mH).

Combine Z_M-Z_D=(Z_M'-Z_B')+Z_U-Z_P with the necessary signed discrepancy and (1):

    (1-o(1))sqrt(mH) <= o(sqrt(mH))+|P|sqrt(H).

Divide by sqrt(mH) to obtain

    |M minus M'| >= (1-alpha-o(1))sqrt(m)
                   = (1-sqrt(2)/3-o(1))N^(1/4).       (2)

In particular an injection matching all middle marks to D within o(N^(5/8)) cyclic displacement is impossible. The conclusion applies uniformly to every perfect core and cut, including arbitrary rotations/multipliers. It complements the macroscopic cardinal deletion obstruction; it does not assert that Omega(m) points must move that far. The unmatched marks are defined relative to a maximum partial matching at the specified displacement radius; no canonical labeling or nearest-neighbor map is assumed.

## 5. Next gate and limitations

The required cancellation of centered variance at all intermediate scales is a necessary condition independent of the reference core. Equation (2) rules out local transport repairs even if they delete a positive fraction of original marks. Fully nonlocal replacement is still open. The next step is an obstruction to this multiscale cancellation for a genuine Sidon middle, or an exact matching/stability theorem that forces the disallowed near-core geometry from other assumptions. Mere macro deletion cannot supply that theorem. The unrestricted #30 conjecture and a strict improvement of the current upper coefficient remain unresolved; these results are conditional structural consequences of saturation in the matched-modulus model. No novelty search has established priority.

## 6. Exact replay

Run python3 singer-middle-transport-replay.py in this directory. Verified six perfect fixtures directly; tested all nonzero shifts, all cuts and h up to the dyadic cap, and seeded partial matchings. The linear/cyclic seam equality and finite energy inequality were tested on random Sidon subsets of translated fixtures (not purported saturation examples). Observed local output:

    {'translate overlap': 196, 'hole counts': 2562,
     'simultaneous cut bound': 54, 'transport bounds': 960,
     'linear energy and cyclic seam': 960}

All are exact integer assertions. The asymptotic deductions are written, not numerically certified. Lean executable unavailable locally; no kernel build or axiom audit. No external submission.
