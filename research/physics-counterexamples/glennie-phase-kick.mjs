
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error();const d=gcd(a,b)*(b<0n?-1n:1n);return [a/d,b/d];};
const qa=([a,b],[c,d])=>Q(a*d+b*c,b*d), qn=([a,b])=>[-a,b], qm=([a,b],[c,d])=>Q(a*c,b*d);
const C=(r=0n,i=0n)=>[Q(r),Q(i)], ca=(a,b)=>[qa(a[0],b[0]),qa(a[1],b[1])], cn=a=>a.map(qn), cm=(a,b)=>[qa(qm(a[0],b[0]),qn(qm(a[1],b[1]))),qa(qm(a[0],b[1]),qm(a[1],b[0]))], cc=([a,b])=>[a,qn(b)];
const M=f=>[0,1,2].map(i=>[0,1,2].map(j=>f(i,j))), add=(a,b)=>M((i,j)=>ca(a[i][j],b[i][j])), neg=a=>M((i,j)=>cn(a[i][j])), sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>M((i,j)=>a[i].map((x,k)=>cm(x,b[k][j])).reduce(ca,C())), sc=(q,a)=>M((i,j)=>a[i][j].map(x=>qm(q,x))), adj=a=>M((i,j)=>cc(a[j][i])), tr=a=>a.map((r,i)=>r[i]).reduce(ca,C());
const eq=(a,b)=>a.every((r,i)=>r.every((x,j)=>x.every(([n,d],k)=>n===b[i][j][k][0]&&d===b[i][j][k][1])));
const I=M((i,j)=>C(i===j?1n:0n)), diag=a=>M((i,j)=>i===j?a[i]:C());
const U=(x,y)=>mul(mul(x,y),x), P=x=>sc(Q(1,2),add(mul(x,x),x)), N=x=>sc(Q(1,2),sub(mul(x,x),x));
const A=diag([C(1),C(-1),C()]), S=mul(A,A);
function house(w){w=w.map(BigInt);const d=w.reduce((s,x)=>s+x*x,0n);return M((i,j)=>[Q((i===j?d:0n)-2n*w[i]*w[j],d),Q(0)]);}
function conj(d,x){return mul(mul(d,x),adj(d));}
function phase(c,s){return diag([[c,s],C(1),C(1)]);}
function instrument(e,c,s){return eq(e,S)?mul(phase(c,s),e):e;}
function F(e,y,c,s){const k=instrument(e,c,s);return mul(mul(k,y),adj(k));}
function E(x,y,c,s){const p=P(x),n=N(x);return sub(sc(Q(2),add(F(p,y,c,s),F(n,y,c,s))),F(add(p,n),y,c,s));}
function L(x,y,c,s){const p=P(x),n=N(x);return sc(Q(1,2),add(sub(F(p,y,c,s),F(sub(I,p),y,c,s)),sub(F(sub(I,n),y,c,s),F(n,y,c,s))));}
function score(a,b,z,c,s){const t=E(z,L(a,b,c,s),c,s);const u=tr(mul(z,sub(E(b,E(a,t,c,s),c,s),E(a,E(b,t,c,s),c,s))));if(u[1][0])throw Error("non-real");return u[0];}
const fmt=([n,d])=>n+"/"+d;
const B=conj(mul(diag([C(1),C(0,1),C(1)]),house([1,2,2])),A);
const Z=conj(house([1,1,2]),A);

const assert=(p,name)=>{if(!p)throw Error(name);};
const eQ=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const p2=x=>[[P(x),Q(2)],[N(x),Q(2)],[mul(x,x),Q(-1)]];
const p1=x=>[[P(x),Q(1,2)],[sub(I,P(x)),Q(-1,2)],[N(x),Q(-1,2)],[sub(I,N(x)),Q(1,2)]];
const prep=x=>[[P(x),Q(1)],[N(x),Q(-1)]];
function direct(a,b,z,c,s){
 let v=Q(0),terms=0,maxKicks=0;
 for(const [r,w] of prep(b))for(const [e,u] of p1(a))for(const [f,t] of p2(z))
 for(const [g,x] of p2(a))for(const [h,y] of p2(b))for(const [l,y2] of prep(z))
 for(const sign of [1,-1]){
  const seq=sign===1?[e,f,g,h]:[e,f,h,g];
  maxKicks=Math.max(maxKicks,seq.filter(k=>eq(k,S)).length);
  const p=tr(mul(l,seq.reduce((v,k)=>F(k,v,c,s),r)));
  assert(p[1][0]===0n&&p[0][0]>=0n&&p[0][0]<=p[0][1],"invalid probability");
  v=qa(v,[w,u,t,x,y,y2].reduce(qm,qm(Q(sign),p[0])));terms++;
 }
 return {v,terms,maxKicks};
}
assert(!eq(S,mul(B,B))&&!eq(S,mul(Z,Z)),"distinct coarse filters");
const alpha=Q(11584,531441),beta=Q(20608,531441);
for(const x of [A,B,Z]) {
 assert(eq(adj(x),x)&&eq(mul(mul(x,x),x),x),"Hermitian spin-1");
 for(const e of [P(x),N(x)]) assert(eq(mul(e,e),e)&&eQ(tr(e)[0],Q(1)),"rank 1");
}
const cases=[[Q(1),Q(0)],[Q(-1),Q(0)],[Q(0),Q(1)],[Q(0),Q(-1)]];
for(const [n,d] of [[1,2],[1,10],[1,100],[1,1000],[2,3],[3,4]]) {
 for(const k of [n,-n])cases.push([Q(d*d-k*k,d*d+k*k),Q(2*d*k,d*d+k*k)]);
}
let termsChecked=0;
for(const [c,s] of cases){
 const j=instrument(S,c,s), k=sub(I,S);
 assert(eQ(qa(qm(c,c),qm(s,s)),Q(1)),"not unitary phase");
 assert(eq(mul(adj(j),j),S)&&eq(mul(adj(k),k),k)&&eq(add(mul(adj(j),j),mul(adj(k),k)),I),"not an instrument");
 assert(eq(mul(k,j),M(()=>C()))&&eq(mul(j,k),M(()=>C())),"not repeatable");
 for(const r of [P(A),N(A)])assert(eq(F(S,r,c,s),r),"changed eigenstate");
 const expected=qa(qm(alpha,qa(Q(1),qn(c))),qm(beta,s));
 const fwd=direct(A,B,Z,c,s), rev=direct(B,A,Z,c,s);
 assert(fwd.terms===864&&rev.terms===864&&fwd.maxKicks===1&&rev.maxKicks===1,"wrong count");
 assert(eQ(fwd.v,expected)&&eQ(rev.v,qn(expected))&&eQ(score(A,B,Z,c,s),expected),"wrong witness");
 termsChecked+=fwd.terms+rev.terms;
}
const c=Q(0),s=Q(1);
const controls=[
 ["A positive rank-one",P(A),B,Z,"0/1"],["A negative rank-one",N(A),B,Z,"0/1"],
 ["B positive rank-one",A,P(B),Z,"357280/14348907"],["B negative rank-one",A,N(B),Z,"36160/14348907"],
 ["C positive rank-one",A,B,P(Z),"1926848/14348907"],["C negative rank-one",A,B,N(Z),"-153664/14348907"],
 ["C=A",A,B,A,"0/1"],["C=B",A,B,B,"0/1"]];
for(const [label,a,b,z,value] of controls)assert(fmt(score(a,b,z,c,s))===value,label);
console.log({phaseCases:cases.length,termsChecked,alpha:fmt(alpha),beta:fmt(beta),smallKick:fmt(score(A,B,Z,Q(9999,10001),Q(200,10001))),controls:controls.map(([k,,,,v])=>[k,v])});
