const n=9,N=1<<n,M=N-1,J=N*N;
const parity=new Uint8Array(N), wt=new Uint8Array(N);
for(let i=1;i<N;i++){wt[i]=wt[i>>1]+(i&1);parity[i]=wt[i]&1;}
const gens=[3<<9,6<<9,24<<9,48<<9,192<<9,384<<9,63,504];
const sy=e=>gens.reduce((s,g,i)=>s|((parity[(e&M)&(g>>9)]^parity[(g&M)&(e>>9)])<<i),0);
const syn=new Uint8Array(J),cls=new Uint8Array(J), w=new Uint8Array(J);
const B=Array.from({length:256},()=>Array.from({length:4},()=>Array(10).fill(0)));
for(let e=0;e<J;e++){syn[e]=sy(e);cls[e]=parity[e>>9]+2*parity[e&M];w[e]=wt[(e&M)|(e>>9)];B[syn[e]][cls[e]][w[e]]++;}
const best=B.map(b=>{const r=b.map((p,i)=>[p,i]).sort((a,b)=>{for(let i=0;i<=9;i++)if(a[0][i]!==b[0][i])return b[0][i]-a[0][i];return 0;});
return r.filter(([a])=>String(a)===String(r[0][0])).map(([,i])=>i);});
const hist={};
for(const b of best)hist[b.length]=(hist[b.length]??0)+1;
const cols=Array.from({length:n},(_,i)=>[1<<i,1<<(i+9),(1<<i)|(1<<(i+9))]);
const full=[];
for(let a=0;a<3**n;a++){let q=a;const L=cols.map(c=>{const v=c[q%3];q=Math.floor(q/3);return v;});full.push(L);}
const D=new Int8Array(1024), cur=new Int32Array(512);
const bestMask=Uint8Array.from(best.map(s=>s.reduce((a,i)=>a|1<<i,0)));
function cube(L){
 D.fill(0);
 for(let m=1;m<512;m++){const j=31-Math.clz32(m&-m);cur[m]=cur[m&(m-1)]^L[j];}
 for(let m=0;m<512;m++){const e=cur[m];D[syn[e]*4+cls[e]]+=parity[m]?1:-1;}
 return D;
}

function ok(p,m){if(!p)throw Error(m);}
function eq(a,b){ok(JSON.stringify(a)===JSON.stringify(b),JSON.stringify({a,b}));}
eq(hist,{1:130,2:126});eq(new Set(syn).size,256);
for(let i=0;i<256;i++){
 let e=0;for(let j=0;j<8;j++)if(i>>j&1)e^=gens[j];
 ok(w[e]<9,"full-support stabilizer observed");
}
const gaps=[], risk=Array(10).fill(0);
for(let s=0;s<256;s++)for(let l=0;l<4;l++){
 const h=best[s], b=B[s], yes=h.includes(l);
 for(let j=0;j<=9;j++)risk[j]+=(yes?2-2/h.length:2)*b[l][j];
 if(!yes)gaps.push(b[h[0]].map((v,i)=>v-b[l][i]));
}
eq(risk,[0,0,234,2874,15354,47898,93582,115038,86670,31566]);
function shift(a,k){
 let r=[0];for(const x of a){const t=[...r.map(x=>k*x),0];r.forEach((x,i)=>t[i+1]+=x);t[0]+=x;r=t;}return r;
}
const G=gaps.map(g=>shift(g,8));
eq(new Set(gaps.map(String)).size,14);
eq(Math.min(...G.map(g=>g[0])),250047);
eq(Math.min(...G.map(g=>g[1])),190512);
ok(G.every(g=>g.slice(2).every(v=>v>=0)),"negative coefficient at z=8");
const inc=new Uint8Array(n*3**8);
const aggregate=new Int32Array(1024), hit=[];
const shiftPhysical=new Int16Array(J);
for(let a=0;a<full.length;a++){
 const L=full[a], z=cols.map((c,i)=>c.indexOf(L[i])===1);
 if(![0,1,2].some(k=>z.every((v,i)=>v===(Math.floor(i/3)===k))))continue;
 hit.push(a);
 const d=cube(L);
 for(let i=0;i<1024;i++)aggregate[i]+=d[i];
 for(let m=0;m<N;m++)shiftPhysical[cur[m]]+=parity[m]?1:-1;
 for(let i=0,t=1;i<n;i++,t*=3){
  const j=a%t+Math.floor(a/(3*t))*t;inc[i*3**8+j]++;
 }
}
eq(hit.length,192);eq(inc.reduce((a,b)=>Math.max(a,b),0),2);
let bestShift=0,maxGap=0;
for(let s=0;s<256;s++){
 const a=4*s,h=best[s], b=h.map(l=>aggregate[a+l]);
 bestShift+=Math.max(...b);
 eq(aggregate[a]+aggregate[a+1]+aggregate[a+2]+aggregate[a+3],0);
 for(const k of h)for(let l=0;l<4;l++)maxGap=Math.max(maxGap,Math.abs(aggregate[a+k]-aggregate[a+l]));
}
eq([bestShift,maxGap],[-9600,1728]);
for(const [x,q] of [[1n,8n],[1n,27n],[2n,27n]]){
 const M=q+3n*x, U=q*x**8n;
 const seq=Array.from({length:10},(_,w)=>2n*q**BigInt(9-w)*x**BigInt(w));
 const S=Array.from({length:256},()=>Array(4).fill(0n));
 let mass=0n;
 for(let e=0;e<J;e++){
  const p=seq[w[e]]+U*BigInt(shiftPhysical[e]);
  ok(p>=0n,"negative atom");mass+=p;S[syn[e]][cls[e]]+=p;
 }
 eq(String(mass),String(2n*M**9n));
 let succ=0n;for(let s=0;s<256;s++){
  const b=S[s], h=best[s];
  const m=h.map(l=>b[l]).reduce((a,b)=>a>b?a:b);
  ok(b.every(x=>x<=m),"a non-iid bin overtook the reference-optimal ties");succ+=m;
 }
 const rQ=risk.reduce((a,c,w)=>a+BigInt(c)*q**BigInt(9-w)*x**BigInt(w),0n);
 eq(String(2n*M**9n-succ-rQ),String(9600n*U));
}
console.log(JSON.stringify({words:J,cubes:hit.length,syndromes:256,optimalTieSizes:hist,aggregateSuccessShift:bestShift,maximumGapShift:maxGap}));
