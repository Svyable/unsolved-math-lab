// Fang 2612.01079v1, Sections 2.1--2.3: exact finite stress controls.
// Coordinates shifted from [1,N] to [0,N-1]. All outcomes retain multiplicity.
const assert=require('node:assert/strict');
function comb(a,k){let out=[];function go(i,s){if(s.length===k){out.push(s.slice());return}
  for(let j=i;j<=a.length-k+s.length;j++){s.push(a[j]);go(j+1,s);s.pop()}}go(0,[]);return out}
function* block(){for(const a of comb([0,1,2,3,4],2))for(const b of comb([5,6,7,8,9],2))yield [...a,...b]}
function* affine(){const C=[0,1,3,4,9,10,12,13],p=29;
  for(const a of C)for(const b of C)for(const c of C)if((a+b-2*c)%p===0)assert(a===b&&b===c);
  for(let a=1;a<p;a++)for(let b=0;b<p;b++){
    const X=C.map(x=>(a*x+b)%p);
    for(const L of comb(X,4)){const S=new Set(L);
      yield [...L,...X.filter(x=>!S.has(x)).map(x=>x+p)].sort((a,b)=>a-b)}
  }}
function hist(A,N){const R=Array(N).fill(0);for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)R[A[j]-A[i]]++;return R}
function local(A,N,w,R){
  const L=A.filter(x=>x<=w).map(x=>2*x+1),Q=A.filter(x=>x>=N-1-w).map(x=>2*(N-1-x)+1);
  const I=new Set(),C=new Set();let ic=0,cc=0;
  for(const E of [L,Q])for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){I.add(Math.abs(E[j]-E[i])/2);ic++}
  for(const x of L)for(const y of Q){C.add((x+y)/2);cc++}
  const esc=[...C].filter(d=>!I.has(d)).length;
  let K=0;for(const E of [L,Q])for(const x of E)K=Math.max(K,E.filter(y=>2*y>x&&y<=x).length);
  const weak=I.size===ic&&C.size===cc&&2*esc>=K*K-(L.length-Q.length)**2;
  const strict=weak&&[...C].every(d=>R[d]<=1);
  return {l:L.length,r:Q.length,esc,K,weak,strict,C:[...C],I:[...I]};
}
function inspect(N,law,w){
  const sums=Array(N).fill(0);let n=0,bad=0,badAP=0,coll=0,eligible=0,passShell=0,pass=0,passAll=0;
  let ex=null;
  for(const A of law){n++;const R=hist(A,N);for(let d=1;d<N;d++)sums[d]+=R[d];
    const c=R.reduce((s,r)=>s+r*(r-1)/2,0);coll+=c;if(!c)continue;bad++;
    const S=new Set(A);if(A.some(x=>A.some(y=>x<y&&S.has(2*y-x))))badAP++;
    const t=local(A,N,w,R);
    if(t.l>=2&&t.r>=2){eligible++;if(t.weak)passShell++;if(t.strict){
      pass++;let all=true;for(let v=0;2*v<N-1;v++)if(!local(A,N,v,R).strict){all=false;break}
      if(all)passAll++;if(!ex)ex={A,c,t,all,duplicates:R.map((r,d)=>({r,d})).filter(x=>x.r>1)};
    }}
  }
  assert(sums.every(x=>x<=n));
  return {N,w,n,bad,badAP,coll,eligible,passShell,pass,passAll,ex,sums};
}
const B=inspect(10,block(),2),F=inspect(58,affine(),14);
assert.deepEqual([B.n,B.bad,B.badAP,B.coll,B.eligible,B.passShell,B.pass],[100,66,40,108,5,0,0]);
assert.deepEqual([F.n,F.bad,F.badAP,F.coll,F.eligible,F.passShell,F.pass,F.passAll],[56840,56840,0,439488,33136,18428,9856,0]);
for(let d=1;d<10;d++){
  // E R(d)=1-d/25 for d<=5, (10-d)*4/25 for d>=5.
  assert.equal(B.sums[d]*25,B.n*(d<=5?25-d:4*(10-d)));
}
for(let d=1;d<58;d++){
  // Common denominator 29*28. Same row 12/812, distinct row and column 16/812.
  const num=d<29?2*(29-d)*12+d*16:d===29?0:(58-d)*16;
  assert.equal(F.sums[d]*812,F.n*num);
}
const A=[0,2,5,7,13],N=14,R=hist(A,N);
assert(R[2]===2&&R[5]===2);
assert(!A.some(x=>A.some(y=>x<y&&A.includes(2*y-x))));
const rows=[];for(let w=0;2*w<N-1;w++){let t=local(A,N,w,R);assert(t.strict);rows.push({w,...t})}
assert(rows.some(t=>t.l>=2&&t.r>=2));
console.log(JSON.stringify({B,F,allStripControl:{A,N,rows}},null,2));
