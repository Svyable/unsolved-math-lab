import assert from 'node:assert/strict';

// Exhaustive finite Sidon sets. Partition into end strips and remaining marks.
let ledgers=0, variances=0, phases=0, ensemble=0;
for(let n=3;n<=13;n++) for(let mask=0;mask<2**n;mask++){
 const a=Array.from({length:n},(_,i)=>i).filter(i=>(mask>>i)&1);
 const ds=new Set(); let sidon=true;
 for(const x of a) for(const y of a) if(y>x){ if(ds.has(y-x)) sidon=false; ds.add(y-x); }
 if(!sidon) continue;
 for(let w=1;w<=Math.floor(n/2);w++){
  const tag=x=>x<w?0:x>=n-w?2:1, k=a.filter(x=>tag(x)===1).length;
  // [bulk, internal endpoint, cross], where cross also includes opposite endpoints.
  const r=Array.from({length:n},()=>[0,0,0]);
  for(const x of a) for(const y of a) if(y>x)
   r[y-x][tag(x)!==tag(y)?2:tag(x)===1?0:1]++;
  for(let d=1;d<n;d++){
   assert.equal(r[d][0]+r[d][1]+r[d][2]+Number(!ds.has(d)),1);
   ledgers++;
  }
  for(let h=1;h<=n+1;h++){
   let s2=0, contrast=0, m=n+h-1;
   for(let x=1-h;x<n;x++){
    const c=a.filter(y=>tag(y)===1 && x<=y && y<x+h).length;
    s2+=c*c; contrast+=(m*c-h*k)**2;
   }
   let rhs=h*k;
   for(let d=1;d<n;d++)rhs+=2*Math.max(0,h-d)*r[d][0];
   assert.equal(s2,rhs);
   assert.equal(contrast,m*(m*rhs-(h*k)**2));
   variances++;
  }
 }
}

// Stationary grid jitter on a ring, restricted away from the wrap-around seam.
for(let q=2;q<=19;q++) for(let d=1;d<3*q;d++){
 let good=0;
 for(let u=0;u<q;u++){ if(u+d>=q)good++; phases++; }
 assert.equal(good,Math.min(d,q));
}
// Exhaustive offset tuples: doubled-distance convention is avoided by directed pairs.
for(let q=2;q<=6;q++){
 const c=4, n=q*c, total=q**c, pairs=Array(n).fill(0);
 const moments=Array(n).fill(0);
 for(let code=0;code<total;code++){
  const a=Array.from({length:c},(_,i)=>i*q+Math.floor(code/q**i)%q);
  for(const x of a)for(const y of a)if(x!==y)pairs[(y-x+n)%n]++;
  for(let s=0;s<n;s++)for(let h=1;h<n;h++){
   const count=a.filter(x=>(x-s+n)%n<h).length;
   moments[h]+=(q*count-h)**2;
  }
 }
 for(let d=1;d<=n-q;d++){
  assert.equal(pairs[d]*q*q,total*c*Math.min(d,q));
  ensemble++;
 }
 // Above one full cell and away from the opposite edge, the two partial cells
 // are distinct, averaging to variance (q²-1)/(3q²).
 for(let h=q;h<=n-q;h++){
  assert.equal(3*moments[h],n*total*(q*q-1));
  ensemble++;
 }
}
console.log(JSON.stringify({ledgers,variances,phases,ensemble}));
