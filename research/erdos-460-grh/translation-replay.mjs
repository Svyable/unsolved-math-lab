// Exact finite replay of the deterministic transfer, not of the RH estimate.
function replayTranslation() {
  const assert = (ok, msg) => { if(!ok) throw Error(msg); };
  const MAX=346, least=Array(MAX+1).fill(Infinity);
  for(let p=2;p<=MAX;p++) if(least[p]===Infinity)
    for(let j=p;j<=MAX;j+=p) least[j]=Math.min(least[j],p);
  let denom=1n;
  for(let j=2;j<=MAX;j++) denom*=BigInt(j);
  const weight=Array.from({length:MAX+1},(_,d)=>d ? denom/BigInt(d) : 0n);
  let pairs=0, shiftedHits=0;
  for (const threshold of [d=>d, d=>Math.floor(Math.sqrt(d))]) {
    for(let n=2;n<=320;n++) {
      let earlier=0n;
      for(let d=1;d<n;d++) if(least[n-d]>threshold(d)) earlier+=weight[d];
      for(let h=0;h<=Math.min(25,n);h++) {
        let later=0n;
        const assigned=new Set();
        for(let d=h+1;d<n+h;d++) if(least[n+h-d]>threshold(d)) {
          const e=d-h;
          assert(!assigned.has(e)&&e>0&&e<n,"invalid or repeated translated hit");
          assert(least[n-e]>threshold(e),"rough hit not preserved");
          assert(weight[e]>=weight[d],"reciprocal weight decreased");
          assigned.add(e); later+=weight[d]; shiftedHits++;
        }
        assert(later<=earlier,"future tail exceeds initial full weight");
        pairs++;
      }
    }
  }
  return {pairs,shiftedHits};
}
console.log(replayTranslation());
