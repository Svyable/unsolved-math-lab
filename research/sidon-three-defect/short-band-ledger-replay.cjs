// Exact finite weighted-distance and cut ledger replay; no external packages.
const assert=require('node:assert/strict');
let sets=0,weighted=0,cuts=0,partitions=0;
for(let N=1;N<=11;N++){
  for(let mask=0;mask<1<<N;mask++){
    const A=Array.from({length:N},(_,i)=>i+1).filter((x,i)=>mask>>i&1);
    const pairs=[],seen=new Set();let sidon=true;
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
      const d=A[j]-A[i];if(seen.has(d))sidon=false;seen.add(d);pairs.push([A[i],A[j],d]);
    }
    if(!sidon)continue;sets++;
    for(let M=1;M<=N;M++){
      const m=BigInt(M),k=BigInt(A.length);
      const W=d=>{let x=BigInt(d);return d<M?4n*(2n*m**3n-3n*x*m*m+x**3n):0n};
      let missing=0n,present=0n;
      for(let d=1;d<M;d++)if(seen.has(d))present+=W(d);else missing+=W(d);
      // All quantities scaled by 3 M^2.
      const diag=4n*k*m**3n;
      const upper=3n*m**4n+4n*(k-1n)*m**3n+m*m;
      assert.equal(upper-(diag+present),missing);weighted++;
      for(let d=1;d<M;d++)assert(W(d)>0n);
    }
    for(let lo=1;lo<=N;lo++)for(let hi=lo;hi<=N;hi++){
      const band=pairs.filter(p=>p[2]>=lo&&p[2]<=hi);
      let total=0;
      for(let c=1;c<N;c++)total+=band.filter(([x,y])=>x<=c&&c<y).length;
      assert.equal(total,band.reduce((s,p)=>s+p[2],0));cuts++;
      for(let h=0;h<=Math.floor(N/2);h++){
        const endpoint=x=>x<=h||x>N-h;
        const owned=band.filter(([x,y])=>endpoint(x)||endpoint(y));
        const bulk=band.filter(([x,y])=>!endpoint(x)&&!endpoint(y));
        const holes=hi-lo+1-band.length;
        assert.equal(bulk.length+owned.length+holes,hi-lo+1);
        assert(holes>=0);partitions++;
      }
    }
  }
}
console.log({sets,weighted,cuts,partitions});
