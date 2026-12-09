// Exact graph and two-level witness checks for QN-21. Run with Node.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
class Q{
  constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denom");
    if(d<0n){n=-n;d=-d}const g=gcd(n,d);this.n=n/g;this.d=d/g}
  add(a){return new Q(this.n*a.d+a.n*this.d,this.d*a.d)}
  neg(){return new Q(-this.n,this.d)}
  sub(a){return this.add(a.neg())}
  mul(a){return new Q(this.n*a.n,this.d*a.d)}
  div(a){return new Q(this.n*a.d,this.d*a.n)}
  sq(){return this.mul(this)}
  le(a){return this.n*a.d<=a.n*this.d}
  eq(a){return this.le(a)&&a.le(this)}
  toString(){return this.n+"/"+this.d}
}
const q=(n,d)=>new Q(n,d), z=q(0), o=q(1), sum=a=>a.reduce((s,v)=>s.add(v),z);
const assert=(v,s)=>{if(!v)throw Error(s)};
function solve(n,edges,s,t){
  const ids=Array.from({length:n},(_,i)=>i).filter(i=>i!==t);
  const L=Array.from({length:n},()=>Array(n).fill(z));
  for(const [i,j,w] of edges){
    L[i][i]=L[i][i].add(w); L[j][j]=L[j][j].add(w);
    L[i][j]=L[i][j].sub(w); L[j][i]=L[j][i].sub(w);
  }
  const A=ids.map(i=>[...ids.map(j=>L[i][j]),i===s?o:z]);
  const k=n-1;
  for(let j=0;j<k;j++){
    const pivot=A[j][j]; assert(pivot.n!==0n,"positive definite grounded Laplacian");
    A[j]=A[j].map(x=>x.div(pivot));
    for(let i=0;i<k;i++)if(i!==j){
      const x=A[i][j]; A[i]=A[i].map((a,b)=>a.sub(x.mul(A[j][b])));
    }
  }
  const h=Array(n).fill(z);ids.forEach((i,j)=>h[i]=A[j][k]);
  for(let i=0;i<n;i++)assert(sum(L[i].map((x,j)=>x.mul(h[j]))).eq(i===s?o:i===t?o.neg():z),"current");
  const r=h[s].sub(h[t]);
  assert(sum(edges.map(([i,j,w])=>w.mul(h[i].sub(h[j]).sq()))).eq(r),"Dirichlet energy");
  return {s,t,h,r};
}
const circle=x=>{const d=o.add(x.sq());return [o.sub(x.sq()).div(d),q(2).mul(x).div(d)]};
const chord=(a,b)=>a[0].sub(b[0]).sq().add(a[1].sub(b[1]).sq());
const K=Array.from({length:5},(_,i)=>Array.from({length:i},(_,j)=>[i,j])).flat();
const G=[
 ["path",6,[[0,1],[1,2],[2,3],[3,4],[4,5]],q(5)],
 ["star",6,[[0,1],[0,2],[0,3],[0,4],[0,5]],q(2)],
 ["complete",5,K,q(2,5)],
 ["weighted cycle",4,[[0,1,2],[1,2,3],[2,3,4],[3,0,1]],q(13,25)],
];
let checks=0;
for(const [name,n,raw,expected] of G){
 const edges=raw.map(([i,j,w=1])=>[i,j,q(w)]);
 const vals=[]; for(let i=0;i<n;i++)for(let j=0;j<i;j++)vals.push(solve(n,edges,i,j));
 const {s,t,h,r}=vals.reduce((a,b)=>a.r.le(b.r)?b:a);
 assert(r.eq(expected),"maximum resistance "+name+": "+r);
 for(const m of [8,32,128,512]){
   const v=h.map(hh=>circle(hh.div(q(m))));
   for(const [x,y] of v)assert(x.sq().add(y.sq()).eq(o),"unit vector");
   const e=sum(edges.map(([i,j,w])=>w.mul(chord(v[i],v[j]))));
   const l=chord(v[s],v[t]);
   assert(l.le(r.mul(e)),"resistance inequality");
   assert(r.mul(q(1,1).sub(q(1,m))).le(l.div(e)),"endpoint near-sharp");
   // Complex scalar environments: l = endpoint diamond².
   // Real planar environments: l/2 = endpoint diamond.
   assert(l.div(q(2)).le(r.mul(e).div(q(2))),"real cap");
   checks++;
 }
 console.log(name+": Rmax="+r);
}
console.log(checks+" exact rational near-sharpness checks");
