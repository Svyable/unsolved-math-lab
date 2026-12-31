# Circular concentration and edit budgets for the Singer middle

Written proof and exact integer replay, 2026-12-09/10. Independent follow-up to [CUT-GEOMETRY.md at 0db45f4](https://github.com/Svyable/unsolved-math-lab/blob/0db45f4f4fde9fca3cb5a8257ec6157336b5dd4e/research/sidon-three-defect/CUT-GEOMETRY.md) and the [boundary-renewal inverse theorem](https://github.com/Svyable/unsolved-math-lab/blob/0db45f4f4fde9fca3cb5a8257ec6157336b5dd4e/research/sidon-three-defect/BOUNDARY-RENEWAL-INVERSE.md). No Lean certification, historical priority claim, new universal Sidon bound, or bounty submission.

## 1. Exact cyclic variance

Let D be a perfect difference set in Z/v with v=q^2+q+1 and K=q+1 marks. For 1<=H<=v let X(t)=|D intersect [t,t+H-1]| in cyclic coordinates. Double counting windows gives

    sum_t X(t)=KH,
    sum_t X(t)^2=KH+H(H-1).

For the second equality, count ordered pairs of positions in a window: each unequal pair of offsets determines one directed nonzero difference, realized exactly once by D. The diagonal contributes KH. With mu=KH/v this gives

    sum_t (X(t)-mu)^2 = q H (1-H/v).                         (1)

If a cyclic interval of s<=H positions contains m core marks, there are H-s+1 distinct starts of length-H windows containing the entire interval. If m>=mu their squared deviation is at least (m-mu)^2; otherwise use the positive part. Therefore

    (H-s+1) max(0,m-mu)^2 <= q H (1-H/v).                   (2)

Uniformly over all perfect cores and all cyclic intervals of length s=o(q^(3/2)), take s=o(H), H=o(q^(3/2)), H>=1, as q->infinity. Then mu=o(sqrt(q)) and m<=(1+o(1))sqrt(q).

## 2. Joint microscopic budget (even for nearby clusters)

Let U_i be pairwise disjoint subsets of D of cardinality m_i, each inside a cyclic interval of s_i<=H positions. The containing windows for that specified interval have H-s_i+1 distinct starts. At each window define J(t) to be the sum of the m_i for which it is one of those containing windows. Disjointness of the U_i gives X(t)>=J(t). For every t,

    (X(t)-mu)^2 >= J(t)^2-2 mu J(t)
                >= sum_{i included at t} m_i^2 - 2 mu J(t).

The first inequality holds because if J>=mu the square is monotone for X>=J, and otherwise its right hand side is nonpositive. Since sum J(t)<=H sum_i m_i, summing and using (1) yields the finite inequality

    sum_i (H-s_i+1)m_i^2 <= qH(1-H/v)+2mu H sum_i m_i.       (3)

For a fixed number of disjoint clusters with all s_i=o(q^(3/2)), (2) bounds every m_i=O(sqrt(q)). Choosing max s_i=o(H), H=o(q^(3/2)) then gives

    sum_i m_i^2 <= (1+o(1))q.                               (4)

No assumption of spatial separation is needed. Uniformity follows because (2) and (3) depend only on the indicated sizes, not positions or the difference set.

## 3. Cut-localized edit inequality

Use the cut at zero and read D in [0,v-1]. Let A be any ordinary Sidon set in the same interval, P=D minus A (deleted core), E=A minus D (inserted marks), and J_w=[0,w-1] union [v-w,v-1]. For 1<=w<=v/6 put

    l=|A intersect [0,w-1]|, r=|A intersect [v-w,v-1]|,
    a_j=|D intersect J_(jw)|,
    deg_w(x)=#{y in D: 0<cyclic_distance(x,y)<=w}.

Then

    binom(l,2)+binom(r,2)
      <= binom(a_3,2)+sum_{x in P minus J_(2w)} deg_w(x).   (5)

Proof: every internal pair of A in either strip has a distinct positive ordinary difference d<=w-1, hence its unique original shorter-arc pair in the perfect core. If that pair wraps the cut, both endpoints belong to J_w. If it does not wrap and both endpoints are retained, Sidon uniqueness forces the original pair to be exactly the endpoint pair under consideration, hence it belongs to J_w. If it does not wrap and a deleted endpoint belongs to J_(2w), both endpoints belong to J_(3w) since the distance is <=w. The only remaining possibility is a deleted endpoint outside J_(2w); charge that edge to its short degree. The map from endpoint pairs to original core edges is injective by uniqueness of the distances. Counting the first three cases by all internal pairs in D intersect J_(3w), and the last by the displayed degree sum (overcounting harmlessly), proves (5). The bound accounts for old retained, cut-freed and deletion-freed slots in a single ledger.

## 4. Consequences at the renewal endpoint scale

Assume the two microscopic endpoint concentrations from the boundary-renewal inverse theorem, with N=v:

    |A intersect [0,w0-1]|, |A intersect [v-w0,v-1]|
          >= (1/sqrt(2)-o(1))sqrt(q),
    w0=o(q^(3/2)).

These are hypotheses on the repaired sets, not an assertion that such Sidon sets exist. Since J_w0 is a single cyclic interval of length 2w0, (2) bounds its native core population by (1+o(1))sqrt(q). Thus necessarily

    |E intersect J_w0| >= (sqrt(2)-1-o(1))sqrt(q).          (6)

The conclusion is uniform over cuts, multipliers and perfect cores. This applies in the matched interval N=v; if the ambient interval differs by a non-negligible gap at the microscopic scale, do not assume the two strips are adjacent cyclically.

There is a stronger joint deletion/insert budget. Enlarge w0 to a width w still o(q^(3/2)) such that a_3-a_1=o(sqrt(q)). To justify this, take widths w0,3w0,...,3^L w0 with L->infinity slowly enough that the last width is o(q^(3/2)). The total increase of core population is O(sqrt(q)) by (2); one adjacent pair therefore has difference O(sqrt(q)/L). If necessary replace w0 by max(1,w0). Along any subsequence take a_1/sqrt(q)->a in [0,1], using (2); then also a_3/sqrt(q)->a.

For a deleted x outside J_(2w), its cyclic w-neighborhood lies outside J_w. Its core subset V_x, including x, occupies a cyclic interval of length 2w+1 and is disjoint from D intersect J_w. By the uniform joint budget (4),

    deg_w(x) <= |V_x| <= (sqrt(1-a^2)+o(1))sqrt(q).

If k=|P| and k/sqrt(q)->kappa<infinity, (5), divided by q, now gives

    1/2 <= a^2/2 + kappa sqrt(1-a^2).

For a<1 divide by the positive square root; a=1 is trivial. If k/sqrt(q) diverges the resulting lower bound is automatic. Thus on every such subsequence

    kappa >= (1/2)sqrt(1-a^2),                              (7)
    liminf |E|/sqrt(q) >= sqrt(2)-a.                       (8)

For (8) use the original endpoint strips inside J_w and subtract at most a_1 old marks. In particular sub-sqrt(q) deletion repairs can work only if the original cyclic core itself has an asymptotically maximal microscopic cluster at the cut (a=1 on every such subsequence). Conversely if a=0, at least (1/2-o(1))sqrt(q) deletions and (sqrt(2)-o(1))sqrt(q) insertions are necessary. Neither condition is sufficient.

If additionally |A|=sqrt(v)+(2sqrt(2)/3+o(1))v^(1/4), its edit balance is |E|-k=(2sqrt(2)/3+o(1))sqrt(q), because q+1-sqrt(v)=O(1). Hence the insertion bound also requires kappa>=sqrt(2)-a-2sqrt(2)/3. This does not contradict the deletion bound or rule out repairs with O(sqrt(q)) edits. No bound on all near-extremal Sidon sets follows, since they need not be close to a perfect cyclic core.

Next gate: prove a strict upper bound a<1 for the maximum microscopic native Singer cluster, or a stronger coupling between endpoint-allocated new distances and the compulsory middle filling. A strict a<1 would force a positive deletion budget by (7); excluding all O(sqrt(q)) edits would require another argument. Do not interpret the finite replay or the insertion lower bound as a new #30 coefficient.

## 5. Exact replay

Run this standard-library Python script. Fixtures are checked directly to be perfect cyclic difference sets; no generator assumption is required. For q=2,3 the cut/edit check enumerates every ordinary Sidon subset of the entire interval at every cut. Larger fixtures use seeded random retained cores and greedy valid completions. All inequalities are checked after multiplying through by v or v^2, with integer arithmetic.

```python
from collections import Counter
from random import Random
from itertools import combinations
from math import comb
DSETS={2:[0,1,3],3:[0,1,3,9],4:[0,1,4,14,16],5:[0,1,3,8,12,18],7:[0,1,3,13,32,36,43,52]}
rng=Random(12345); counts=Counter()
def arc(t,h,v):return {(t+i)%v for i in range(h)}
def J(w,v):return arc(-w,2*w,v)
def sidon(A):
 ds=[b-a for a,b in combinations(sorted(A),2)];return len(ds)==len(set(ds))
def circ(x,y,v):return min((x-y)%v,(y-x)%v)
for q,D in DSETS.items():
 v=q*q+q+1;K=q+1;D=set(D)
 assert Counter((x-y)%v for x in D for y in D if x!=y)==Counter(range(1,v))
 for h in range(1,v+1):
  X=[len(D&arc(t,h,v)) for t in range(v)]
  assert sum((v*x-K*h)**2 for x in X)==v*q*h*(v-h)
  counts['variance']+=1
  for s in range(1,h+1):
   for t in range(v):
    m=len(D&arc(t,s,v)); a=max(0,v*m-K*h)
    assert (h-s+1)*a*a<=v*q*h*(v-h)
    counts['single cluster']+=1
  for _ in range(50):
   s1=rng.randint(1,h);s2=rng.randint(1,h)
   U=D&arc(rng.randrange(v),s1,v); V=(D&arc(rng.randrange(v),s2,v))-U
   a,b=len(U),len(V)
   assert v*((h-s1+1)*a*a+(h-s2+1)*b*b)<=q*h*(v-h)+2*K*h*h*(a+b)
   counts['joint cluster']+=1
 for c in range(v):
  Dc={(x-c)%v for x in D}
  if q<=3:
   As=[{i for i in range(v) if mask>>i&1} for mask in range(1<<v)]
  else:
   As=[]
   for _ in range(60):
    A={x for x in Dc if rng.randrange(3)}; pool=list(set(range(v))-A);rng.shuffle(pool)
    for x in pool:
     if sidon(A|{x}):A.add(x)
    As.append(A)
  for A in As:
   if not sidon(A):continue
   for w in range(1,v//6+1):
    left=len(A&set(range(w)));right=len(A&set(range(v-w,v)))
    far=(Dc-A)-J(2*w,v)
    assert comb(left,2)+comb(right,2)<=comb(len(Dc&J(3*w,v)),2)+sum(sum(0<circ(x,y,v)<=w for y in Dc) for x in far)
    counts['cut/edit']+=1
print(dict(counts))
```

Observed output: {'variance': 129, 'single cluster': 115827, 'joint cluster': 6450, 'cut/edit': 61627}. Total 184033 assertion cases (excluding fixture checks). No Lean/lake executable in the local runtime; no formal build or axiom audit. The elementary finite and asymptotic proofs remain written mathematics pending certification.
