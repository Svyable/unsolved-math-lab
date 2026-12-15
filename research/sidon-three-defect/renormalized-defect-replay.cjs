// Exact finite checks of the pair-measure / boxcar autocorrelation bridge.
// Discrete version, no asymptotic or renewal claims checked here.
const assert=require('node:assert/strict');
let sets=0,convolution=0,defect=0,seam=0;
function add(m,k,v){m.set(k,(m.get(k)||0)+v)}
function corr(m){const q=new Map();for(const [x,a] of m)for(const [y,b] of m)add(q,y-x,a*b);return q}
for(let N=1;N<=11;N++)for(let mask=0;mask<1<<N;mask++){
  const A=Array.from({length:N},(_,i)=>i).filter(i=>mask>>i&1);
  const p=corr(new Map(A.map(x=>[x,1])));
  if([...p].some(([d,v])=>d!==0&&v>1))continue;
  sets++;
  const holes=new Map();
  for(let d=1;d<N;d++)if(!p.has(d)){holes.set(d,1);holes.set(-d,1)}
  for(let h=1;h<=N;h++){
    const f=new Map();
    for(const a of A)for(let i=0;i<h;i++)add(f,a+i,1);
    const q=corr(f);
    for(let t=-(N+h);t<=N+h;t++){
      let v=0,full=0,miss=0;
      for(const [d,c] of p)v+=c*Math.max(0,h-Math.abs(t-d));
      for(let d=1-N;d<N;d++)if(d!==0)full+=Math.max(0,h-Math.abs(t-d));
      for(const d of holes.keys())miss+=Math.max(0,h-Math.abs(t-d));
      assert.equal(q.get(t)||0,v);convolution++;
      assert.equal(v,A.length*Math.max(0,h-Math.abs(t))+full-miss);defect++;
    }
  }
  // v=N is a physical circumference, not a matched cardinality assumption.
  for(let d=1;d<N;d++){
    const cross=A.reduce((s,x)=>s+A.filter(y=>y-x===N-d).length,0);
    const direct=p.get(d)||0;
    assert.equal(direct+cross-1,cross-(holes.get(d)||0));seam++;
  }
}
console.log({sets,convolution,defect,seam});
