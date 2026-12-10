// node attachment-budget.js
// Finite arithmetic replay; proofs in ATTACHMENT-BUDGET.md are unbounded.
const barrier=k=>2*k+Math.floor((k+1)/2)+1;
let instances=0, endpointChecks=0, saturated=0;
for(let k=2;k<=400;k++) for(let r=0;2*k+r<barrier(k);r++){
  const m=2*k+r+2;
  if(!(r<k && 2*k+2-2*r>k && r<k+1)) throw Error('separation');
  for(let w=0;w<=r;w++){
    const h=2*k+r-w, a=r-w;
    const gap2=2*(m*k*(h-k)-r*w*(k+1))-k*h*(h-1);
    const expansion=2*((r+3)*k*k-r*r*(k+1))+a*(2*r*(k+1)+k*(2*r+5-a));
    if(gap2!==expansion || gap2<=0)throw Error('pair count');
    for(const delta of new Set([w,r])){
      const e=r-delta;
      if(h-2*k-e!==delta-w || delta-w<0)throw Error('surplus');
      endpointChecks++;
    }
    instances++;
  }
}
for(let k=1;k<=100;k++)for(let b=1;b<=100;b++)for(let s=2*k;2*b*(s-2*k)<k*(b+1);s++){
  if((s*b)%k!==0) continue;
  const m=s*b/k;
  if(!(2*m*k*(s-k)>(b-1)*s*(s-1) && 2*b-2*(m-2*b)>b-1))throw Error('saturation');
  saturated++;
}
console.log({instances,endpointChecks,saturated,examples:[2,3,4,5,10,30,100].map(k=>[k,barrier(k)])});
