// Exact comparable-scale ownership bridge; use twice-shifted offsets 2x+1.
const assert=require('node:assert/strict');
let sets=0,cases=0,matched=0,large=0,comparable=0,gateChecks=0;
for(let N=2;N<=13;N++)for(let mask=0;mask<1<<N;mask++){
  const A=Array.from({length:N},(_,i)=>i).filter(i=>mask>>i&1);
  const owner=new Map();let ok=true;
  for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
    const d=A[j]-A[i];if(owner.has(d))ok=false;owner.set(d,[A[i],A[j]]);
  }
  if(!ok)continue;sets++;
  for(let w=0;2*w<N-1;w++){
    const L=A.filter(x=>x<=w).map(x=>2*x+1);
    const R=A.filter(x=>x>=N-1-w).map(x=>2*(N-1-x)+1).sort((a,b)=>a-b);
    const E=[L,R], n=L.length+R.length;
    const I=new Map(), C=new Map();
    for(let side=0;side<2;side++)for(const x of E[side])for(const y of E[side])if(x>y){
      const d=(x-y)/2;assert(!I.has(d));I.set(d,{side,x,y});
    }
    for(const u of L)for(const v of R){
      const d=(u+v)/2;assert(!C.has(d));C.set(d,{u,v});
    }
    // max over real h: membership changes at point or half point.
    let K=0;
    const cuts=[0,...E.flat().flatMap(x=>[x/2,x])].sort((a,b)=>a-b);
    const tests=[...cuts,...cuts.slice(1).map((x,i)=>(x+cuts[i])/2)];
    for(const h of tests)for(const a of E)K=Math.max(K,a.filter(x=>h<x&&x<=2*h).length);
    let intersection=0;const charge=new Map();
    for(const [d,{u,v}] of C){
      if(!I.has(d))continue;
      intersection++;matched++;
      const {side,x,y}=I.get(d);
      const z=Math.max(u,v),zs=u>=v?0:1;
      assert.equal(x-y,u+v);assert(x>z);
      if(x<4*z){
        comparable++;assert(z>x/4&&z<x);
        const key=[side,x,zs,z].join(':');
        charge.set(key,(charge.get(key)||0)+1);
        assert(charge.get(key)<=2);
      }else{
        large++;assert(x>4*z);assert(y>x/2&&y<x);
      }
    }
    const esc=C.size-intersection;
    assert(intersection<=9*n*K);
    assert(esc>=L.length*R.length-9*n*K);
    assert(2*esc>=K*K-(L.length-R.length)**2);
    cases++;
    // Graph of escaped distances with both owners outside endpoint strips.
    const seenL=new Set(),seenR=new Set(),seenSum=new Set();
    for(const [d,{u,v}] of C){
      if(I.has(d)||!owner.has(d))continue;
      const [x,y]=owner.get(d);
      if(x<=w||y>=N-1-w)continue;
      const a=(u-1)/2,b=N-1-(v-1)/2;
      // For each endpoint, no two edges can have the same lower (or upper) owner.
      for(const [key,seen] of [[a+':'+x,seenL],[a+':'+y,seenR]]){
        assert(!seen.has(key));seen.add(key);
      }
      // right endpoint version tracked with distinct tag
      for(const [key,seen] of [['R'+b+':'+x,seenL],['R'+b+':'+y,seenR]]){
        assert(!seen.has(key));seen.add(key);
      }
      // cyclic sum collision: x+a and y+b differ by N
      assert.equal(y+b-x-a,N);
      const key=x+a;assert(!seenSum.has(key));seenSum.add(key);
      gateChecks++;
    }
  }
}
console.log({sets,cases,matched,large,comparable,gateChecks});
