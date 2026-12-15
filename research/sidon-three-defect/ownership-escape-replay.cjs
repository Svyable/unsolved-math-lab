// Exact endpoint ownership / dyadic shell escape inequalities.
// No analytic or asymptotic certification.
const assert=require('node:assert/strict');
let sets=0,stripCases=0,thresholdCases=0,partnerChecks=0,strictExamples=0;
function differences(a){
  const d=new Set();
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
    const x=a[j]-a[i];assert(!d.has(x));d.add(x);
  }
  return d;
}
for(let N=1;N<=12;N++){
  for(let mask=0;mask<(1<<N);mask++){
    const A=Array.from({length:N},(_,i)=>i).filter(i=>(mask>>i)&1);
    const owner=new Map();let good=true;
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
      const d=A[j]-A[i];
      if(owner.has(d))good=false;
      owner.set(d,[A[i],A[j]]);
    }
    if(!good)continue;sets++;
    for(let w=0;2*w<N-1;w++){
      const L=A.filter(x=>x<=w),R=A.filter(x=>x>=N-1-w).map(x=>N-1-x).sort((a,b)=>a-b);
      const I=new Set([...differences(L),...differences(R)]);
      assert.equal(I.size,L.length*(L.length-1)/2+R.length*(R.length-1)/2);
      const C=new Set();
      for(const l of L)for(const r of R)C.add(1+l+r);
      assert.equal(C.size,L.length*R.length);
      const escape=[...C].filter(d=>!I.has(d));
      assert.equal(2*escape.length-2*[...I].filter(d=>!C.has(d)).length,
        L.length+R.length-(L.length-R.length)**2);
      stripCases++;
      for(let h=1;h<=N;h++){
        const count=(a,lo,hi)=>a.filter(x=>lo<x&&x<=hi).length;
        const l0=count(L,-1,h),r0=count(R,-1,h),l1=count(L,h,2*h),r1=count(R,h,2*h);
        const lhs=2*escape.length;
        const rhs=(l0-r0)**2+l1*l1+r1*r1-(L.length-R.length)**2+
          L.length+R.length-l0-r0-l1-r1;
        assert(lhs>=rhs);thresholdCases++;
        if(rhs>0)strictExamples++;
      }
      for(const l of L)for(const r of R){
        const d=1+l+r;
        if(!owner.has(d)||I.has(d))continue;
        const [x,y]=owner.get(d),z=N-1-r;
        if(!(l<x&&y<z))continue;
        const e=Math.min(y-l,z-x);
        assert(e>d&&e<N/2+0.5);
        assert(owner.has(e)&&owner.has(N-e));
        assert.equal((y-l)+(z-x),N);
        partnerChecks++;
      }
    }
  }
}
console.log({sets,stripCases,thresholdCases,partnerChecks,strictExamples});
