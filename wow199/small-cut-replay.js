// node small-cut-replay.js
// k = 2; enumerate row multisets (component columns stay labeled).
const pop = x => x ? 1 + pop(x & (x-1)) : 0;
for (const s of [4,5]) {
  const k=2, m=s+2;
  const masks=Array.from({length:(1<<m)-1},(_,i)=>i+1)
    .filter(x=>pop(x)>=k && pop(x)<=k+1);
  const row=[], deg=Array(m).fill(0);
  let degreeFeasible=0, pairFeasible=0, connected=0;
  function check() {
    if (deg.some(d=>d<k)) return;
    degreeFeasible++;
    for (let j=0;j<s;j++) for (let i=0;i<j;i++)
      if ((row[i]&row[j]) && pop(row[i]^row[j])>k) return;
    pairFeasible++;
    let reach=1;
    for(let q=0;q<s;q++) for(let j=0;j<s;j++) if(reach>>j&1)
      for(let i=0;i<s;i++) if(pop(row[i]^row[j])<=k) reach|=1<<i;
    // This reachability graph allows every possible cut edge or shared component.
    if(reach===(1<<s)-1) connected++;
  }
  function go(start, edges) {
    if(edges+(s-row.length)*(k+1)<m*k)return;
    if(row.length===s){check();return;}
    for(let i=start;i<masks.length;i++){
      const a=masks[i]; row.push(a);
      for(let j=0;j<m;j++)deg[j]+=a>>j&1;
      go(i,edges+pop(a));
      for(let j=0;j<m;j++)deg[j]-=a>>j&1;
      row.pop();
    }
  }
  go(0,0);
  if (connected !== 0 || degreeFeasible !== (s===4 ? 85 : 10850)) throw Error("mismatch");
  console.log({s,degreeFeasible,pairFeasible,connected});
}
