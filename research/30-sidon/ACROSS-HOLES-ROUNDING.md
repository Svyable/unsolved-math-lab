# Sidon insertion repair: average over holes

Written theorem with exact finite controls, not Lean or a new Sidon size bound.

Let A be an m-element integer Sidon set in [0,N], using unique unordered pair sums including doubles. At a vacant integer x, let G_x be the integral minus fractional hitting cost of the insertion conflicts x+p=a+b and the possible reflected pair a+b=2x. Let L_x and R_x count marks on the two sides, D_x count a in A with 2a−x in A, and I_x indicate a reflected pair. For any set H of holes, let T_H count unordered triples of distinct marks whose mean is an integer hole in H. Then
```
Σ_(x∈H) G_x ≤ Σ_(x∈H) min(L_x/2,R_x/2,m/20) + T_H/5 + m(m−1)/20 + Σ_(x∈H) I_x.
```
If m²/N → 1, the mean over all vacant integers of [0,N] is at most (101/1800+o(1))m. This improves the pointwise m/12+o(m) bound in the near-saturation regime only as a mean bound. It does not show o(m), bound the worst hole, or improve the leading Sidon size estimate.

## Proof of the finite bound

Omit the reflected row first. An ordinary conflict has a parent p and summand pair (a,b), possibly a=b. Each mark is parent in at most one row by unique pair sums, and is a summand in at most one row by unique directed nonzero differences: from x+p=a+b, p−b=a−x≠0. A mark shared by two rows is therefore a parent in one and a summand in the other. Opposite parallel incidences may be collapsed to one graph edge, as each covers the same two rows. Orient edges from the parent row to the row using it as summand, choosing either orientation for a collapsed opposite pair. Outdegree is at most one, so simple cycles of length at least three are directed.

For r rows, the two ordinary repair costs are r−ν and r−ν_f, where ν and ν_f are matching and fractional matching on the intersection graph. For the fractional identity, assign one unit of each row’s demand among its marks, at most each mark’s proposed weight per incidence. On a shared mark, the minimum of its two demand allocations defines a saving, and these savings form a fractional matching. Conversely a fractional edge of weight t pays t on both rows via a shared mark, and remaining row demand is paid independently. For integral costs use 0/1 demands or the same covering argument with disjoint matching edges. The extreme fractional matching on this outdegree-one graph consists of unit edges and odd cycles of half-edges: a fractional component with a leaf has too few tight vertex constraints, and an even cycle permits an alternating perturbation. Rounding each fractional odd cycle loses at most 1/2, so the gap is at most C_x/2 for the number C_x of odd simple cycles of length at least three.

On a directed cycle edge from parent p to parent q, its companion is w=x+q−p. Companions are all distinct by directed difference uniqueness. A companion different from p cannot itself be a cyclic parent: its unique summand use would give q another incoming cycle edge. A companion equal to p charges one of the D_x doublings. Each cycle has a companion on either side of x, since the centered companions sum to 0 and none equals x. If K is the total length of these cycles and c3_x counts triangles, these facts give
```
C_x ≤ min(L_x,R_x),    2K−D_x ≤ m,    K≥5C_x−2c3_x.
```
The reflected pair adds at most I_x to the gap. Combining the inequalities yields G_x ≤ min(L_x/2,R_x/2,m/20)+c3_x/5+D_x/20+I_x.

A triangle charges its unordered companion triple globally at most once. Its mean determines x, and each w−x recovers the unique ordered pair (q,p). A doubling charges the ordered pair (a,2a−x), determining x; hence ΣD_x≤m(m−1). Summing gives the result.

## Passing to the mean at near saturation

Let h=floor(N^(3/4)) and g(y)=|A∩[y−h+1,y]| for 0≤y<N+h. Then Σg=hm and Σg²≤hm+h(h−1), since each positive difference is unique. With constant mean hm/(N+h) the squared error is o(h²) when m²∼N. Cauchy–Schwarz bounds every prefix error by o(h√N), uniformly. The sums up to x and up to x+h−1 bracket h|A∩[0,x]|; after dividing by h this gives |A∩[0,x]|=mx/N+o(m) uniformly.

For counts m_r modulo 3, apply the same sliding count separately on the three compressed sets (a−r)/3, using a padded length ℓ=floor(N/3)+h+1. Combined overlaps are still at most h(h−1) because a difference 3d occurs at most once across the classes. Cauchy–Schwarz yields Σm_r² ≤ ℓ(1+m/h)=(1/3+o(1))m², hence every m_r=m/3+o(m). A companion triple summing to 0 modulo 3 either uses three from one class or one from each class. Thus T_H ≤ Σ_r binom(m_r,3)+m_0m_1m_2=(1/18+o(1))m³.

Now |H|∼N∼m² over all holes. The normalized endpoint-cap term averages to the integral of min(t/2,(1−t)/2,1/20) on [0,1], namely 9/200. The triple term adds at most 1/90, while the remaining terms contribute O(1) to the mean. Together this gives 101/1800.

## Exact finite controls

This JavaScript enumerates 21,762 Sidon sets in [0,23] with at least two marks, 423,376 holes, and 3,250 triangles, checking the global companion injection and the side/mark charges. Separately, a 5-cycle can attain the no-triangle term: use A={1,10,100,1000,10000,9,90,900,9000,−9999}, x=0. All 55 pair sums are distinct, and the five ordinary conflicts have integral cost 3 and fractional cost 5/2.

```js
const W=24; let sets=0,holes=0,tri=0;
const ok=b=>{if(!b)throw Error("Sidon charge failed")};
function run(A,S){
 if(A.length>=2){
  sets++;const seen=new Set(),M=new Set(A);
  for(let x=0;x<W;x++)if(!M.has(x)){
   holes++;const out=new Map();
   for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++){
    const q=A[i]+A[j]-x;
    if(M.has(q)){out.set(A[i],[q,A[j]]);out.set(A[j],[q,A[i]])}
   }
   const used=new Set();let C=0,c3=0,K=0;
   for(const p of A){
    const path=[];let z=p;
    while(out.has(z)&&!path.includes(z)){path.push(z);z=out.get(z)[0]}
    if(z!==p||path.length<3||path.length%2===0||p!==Math.min(...path))continue;
    C++;K+=path.length;
    const w=path.map(a=>out.get(a)[1]).sort((a,b)=>a-b);
    ok(w[0]<x&&w.at(-1)>x);
    for(const a of w){ok(!used.has(a));used.add(a)}
    if(path.length===3){
     tri++;c3++;ok(w.reduce((a,b)=>a+b,0)===3*x&&!seen.has(w.join(",")));
     seen.add(w.join(","));
    }
   }
   const d=A.filter(a=>M.has(2*a-x)).length;
   ok(2*K-d<=A.length&&10*C-4*c3<=A.length+d);
   ok(C<=Math.min(A.filter(a=>a<x).length,A.filter(a=>a>x).length));
  }
 }
 for(let b=(A.at(-1)??-1)+1;b<W;b++){
  const ns=[...A,b].map(a=>a+b);
  if(!ns.some(z=>S.has(z)))run([...A,b],new Set([...S,...ns]));
 }
}
run([],new Set());
ok(sets===21762&&holes===423376&&tri===3250);
console.log({sets,holes,tri});
```

Next proof obligation: bound the density of the charged triangles using near saturation beyond residue equidistribution, or show that a near-extremal sequence can realize a linear mean gap.
