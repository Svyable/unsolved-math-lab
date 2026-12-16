
// Exact finite certificate of the syndrome-dependent leading penalty.
function fn(n,k,G,L){
 const N=1<<n,M=N-1,J=N*N,S=1<<(n-k),C=1<<(2*k);
 const p=x=>x?1^p(x&(x-1)):0,popWeight=x=>x.toString(2).replaceAll("0","").length;
 const sym=(a,b)=>p(((a&M)&(b>>n))^((b&M)&(a>>n)));
 const bv=(e,L)=>L.reduce((a,x,i)=>a|(sym(e,x)<<i),0);
 if(new Set(Array.from({length:S},(_,b)=>G.reduce((a,e,i)=>a^((b>>i&1)?e:0),0))).size!==S||
     G.some(a=>G.some(b=>sym(a,b))||L.some(b=>sym(a,b)))||!sym(L[0],L[1]))throw Error("invalid stabilizer and logical axes");
 let distance=n+1;
 for(let e=1;e<J;e++)if(G.every(g=>!sym(e,g))&&L.some(l=>sym(e,l)))distance=Math.min(distance,popWeight((e&M)|(e>>n)));
 const idx=[],B=Array.from({length:S},()=>Array.from({length:C},()=>Array(n+1).fill(0)));
 for(let e=0;e<J;e++){
  const x=e&M,z=e>>n,k=(x|z).toString(2).replaceAll("0","").length,sy=bv(e,G),l=bv(e,L);
  idx[e]=C*sy+l;B[sy][l][k]++;
 }
 const opt=B.map(a=>{let best;let list=[];a.forEach((b,i)=>{const c=b.slice(0,n-1);const off=best?c.findIndex((x,j)=>x!==best[j]):-1;if(!best||(off>=0&&c[off]>best[off])){best=c;list=[i];}else if(off<0)list.push(i);});return list;});
 const best=B.map((a,s)=>{const max=Math.max(...opt[s].map(l=>a[l][n-1]));return opt[s].filter(l=>a[l][n-1]===max);});
 const full=[];
 for(let t=1;t<S;t++){
  let e=0;for(let i=0;i<G.length;i++)if(t>>i&1)e^=G[i];if(((e&M)|(e>>n))===M)full.push(e);
 }
 if(full.length===0)return [];
 let allowed=0,good=[],bad=[];
 for(let word=0;word<3**n;word++){
  const seq=[];let a=word;for(let i=0;i<n;i++){const v=a%3;seq.push((v===1?0:1<<i)|(v===0?0:1<<(i+n)));a=Math.floor(a/3);}
  const anti=full.some(g=>seq.every(x=>sym(x,g)));
  const d=Array(C*S).fill(0);for(let m=0;m<N;m++){
    let e=0;for(let i=0;i<n;i++)if(m>>i&1)e^=seq[i];d[idx[e]]+=p(m^M)?-1:1;
  }
  let cost=0,dec=0;
  for(let s=0;s<S;s++){
    const max=Math.max(...opt[s].map(l=>B[s][l][n-1]));
    cost-=Math.max(...opt[s].map(l=>d[C*s+l]+B[s][l][n-1]-max));
    dec-=best[s].reduce((x,l)=>x+d[C*s+l],0)/best[s].length;
  }
  if(!anti){allowed++;good.push({word,cost,dec,d});}
  else bad.push({word,cost,dec,d});
 }
 return {allowed,full,badMax:Math.max(0,...bad.map(r=>r.cost)),goodMax:Math.max(0,...good.map(r=>r.dec)),bad:bad.filter(r=>r.cost>0),good,badAll:bad,opt,best,B,G,L,distance};
}

const r=fn(5,1,[676,266,5,92],[796,781]);
const pos=[...r.good,...r.badAll].filter(t=>t.dec>0);

const req=(b,msg)=>{if(!b)throw Error(msg);};
req(r.distance===2&&r.allowed===99&&r.full.length===6,"distance or histogram census");
req(r.good.every(a=>a.dec<=0),"calibrated leading loss should vanish");
const all=[...r.good,...r.badAll].sort((a,b)=>a.word-b.word),P=new Set(pos.map(a=>a.word)),rows=new Map(),fullRows=[];
for(let i=0,t=1;i<5;i++,t*=3)for(let a=0;a<3**4;a++){
 const j=a%t+Math.floor(a/t)*3*t,sub=[j,j+t,j+2*t];fullRows.push(sub);
 rows.set(sub.filter(w=>P.has(w)).join(","),sub);
}
const primal=new Set([6,13,23,30,43,53,84,114]);
req(fullRows.every(row=>row.filter(x=>primal.has(x)).length<=1),"infeasible one-hole row");
const positiveRows=[[6,7,8],[6,15,24],[30,31,32],[30,39,48],[13,94],[23,104],
 [84,85,86],[84,93,102],[114,115,116],[114,123,132],[43,124],[53,134]];
const dual=positiveRows.map(row=>rows.get(row.join(",")));
req(dual.every(Boolean)&&all.every(t=>dual.filter(row=>row.includes(t.word)).length>=t.dec),"infeasible packing dual");
const delta=all.filter(t=>primal.has(t.word)).reduce((v,t)=>v.map((x,j)=>x+t.d[j]),Array(64).fill(0));
let bayes=0;
for(let s=0;s<16;s++){
 const c=Math.max(...r.opt[s].map(l=>r.B[s][l][4]));
 bayes-=Math.max(...r.opt[s].map(l=>delta[4*s+l]+r.B[s][l][4]-c));
}
req(bayes===dual.length&&bayes===12,"primal/dual leading excess mismatch");
// The leading primal is realized by actual noise at small rational rates.
for(const [x,q] of [[1n,5n],[1n,20n],[1n,60n]]){
 for(let e=0;e<1024;e++){
  const bits=(e&31)|(e>>5),w=bits.toString(2).replaceAll("0","").length;
  let count=0;
  for(const a of primal){
   let ok=true;
   for(let i=0;i<5;i++)if(bits>>i&1){
    const v=Math.floor(a/3**i)%3;
    if(((e>>i)&1)!==+(v!==1)||((e>>(i+5))&1)!==+(v!==0)){ok=false;break;}
   }
   count+=+ok;
  }
  const mass=q**BigInt(5-w)*x**BigInt(w)+BigInt((5-w)%2?-count:count)*q*x**4n;
  req(mass>=0n,"negative physical atom");
 }
}
console.log(JSON.stringify({distance:r.distance,fullStabilizers:r.full.length,cubes:all.length,admissibleCubes:r.allowed,
 withFullSyndrome:0,withoutSyndrome:bayes,positiveDecoderCosts:pos.length,dualRows:dual.length}));
