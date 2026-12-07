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
const D=new Int16Array(1024), cur=new Int32Array(512);
const bestMask=Uint8Array.from(best.map(s=>s.reduce((a,i)=>a|1<<i,0)));
function cube(L){
 D.fill(0);
 for(let m=1;m<512;m++){const j=31-Math.clz32(m&-m);cur[m]=cur[m&(m-1)]^L[j];}
 for(let m=0;m<512;m++){const e=cur[m];D[syn[e]*4+cls[e]]+=parity[m]?1:-1;}
 return D;
}


function code(a){const blocks=[];for(let b=0;b<3;b++){
 let z=0,y=0;for(let j=0;j<3;j++){const k=a%3;z+=+(k===1);y^=+(k===2);a=Math.floor(a/3);}
 blocks.push(z?z+1:y);
}return blocks.sort().join("");}
const keys=[...new Set(full.map((_,i)=>code(i)))].sort();
const idx=full.map((_,i)=>keys.indexOf(code(i)));
const accum=keys.map(()=>new Int32Array(1024));
for(let i=0;i<full.length;i++){const d=cube(full[i]),acc=accum[idx[i]];d.forEach((x,j)=>acc[j]+=x);}
const rows=new Map();
for(let i=0,t=1;i<n;i++,t*=3)for(let a=0;a<3**8;a++){
 const j=a%t+Math.floor(a/t)*3*t, row=Array(keys.length).fill(0);
 for(let k=0;k<3;k++)row[idx[j+k*t]]++;
 rows.set(row.join(),row);
}
const tie=best.map((la,s)=>[...new Set(la.map(l=>accum.map(a=>a[4*s+l]).join()))]);
const lin=tie.map(t=>t.map(x=>x.split(",").map(Number)));
const costs=keys.map((_,i)=>lin.reduce((c,a)=>c-a[0][i],0));

function assert(x,m){if(!x)throw Error(m);}
const X=keys.map(k=>({112:1,113:2,"001":2,"002":1,"012":2,"003":2,"000":1,"014":4})[k]??0);
const R=[...rows.values()];
const dualTerms=[
 [1408,["000","001","002"]],[2752,["002","002","003"]],
 [2080,["003","003","004"]],[512,["001","011","012"]],
 [7232,["012","012","013"]],[3872,["013","013","014"]],
 [544,["004","014","024"]],[3456,["112","112","113"]],
 [1728,["113","113","114"]],[576,["014","114","124"]]];
const dot=(x,y)=>x.reduce((z,v,i)=>z+v*y[i],0);
const dual=keys.map(()=>0);
for(const [d,labels] of dualTerms){
 const row=keys.map(k=>labels.filter(l=>l===k).length);
 assert(rows.has(row.join()),"unrecognized dual row");
 row.forEach((v,i)=>dual[i]+=d*v);
}
assert(keys.length===35&&R.length===45,"orbit census");
assert(tie.every(t=>t.length===1),"symmetrized law splits a tie");
assert(R.every(row=>dot(row,X)<=4)&&X.every(v=>v>=0),"primal infeasible");
assert(dual.every((v,i)=>v>=costs[i]),"dual infeasible");
assert(dot(costs,X)===4*24160&&dualTerms.reduce((a,[d])=>a+d,0)===24160,"nonmatching objective");
assert(costs.reduce((a,b)=>a+b,0)===6144,"wrong iid subtraction");
function shift(a,k){
 let r=[0];for(const x of a){const t=[...r.map(x=>k*x),0];r.forEach((x,i)=>t[i+1]+=x);t[0]+=x;r=t;}return r;
}
let min1=Infinity,min2=Infinity;
for(let j=0;j<256;j++)for(const l of best[j])for(let r=0;r<4;r++)if(!best[j].includes(r)){
 const dif=accum.map(v=>v[j*4+l]-v[j*4+r]);
 const d=dot(dif,X),b=dif.reduce((z,x)=>z+x,0);
 const g=B[j][l].map((v,i)=>4*(v-B[j][r][i]));const gp=[...g];gp[8]+=d;gp[9]+=3*d-4*b;
 const h1=shift(g,4),h2=shift(gp,4);min1=Math.min(min1,h1[0]);min2=Math.min(min2,h2[0]);
 assert(h1.every(x=>x>=0)&&h2.every(x=>x>=0),"negative gap coefficient after translation");
}
assert(min1===13500&&min2===14588,"gap constants");
const XS=new Int32Array(J);
for(let a=0;a<full.length;a++){
 const u=X[idx[a]];if(!u)continue;
 cube(full[a]);
 for(let m=0;m<512;m++)XS[cur[m]]+=u;
}
for(const [x,q] of [[1n,4n],[2n,17n],[1n,100n]]){
 const M=q+3n*x;
 const S=Array.from({length:256},()=>Array(4).fill(0n));
 let mass=0n;
 for(let e=0;e<J;e++){
   const k=9-w[e];const V=4n*q**BigInt(k)*x**BigInt(9-k)
      +BigInt(k%2?-1:1)*(BigInt(XS[e])*M*x**8n-4n*3n**BigInt(k)*x**9n);
   assert(V>=0n,"negative physical mass");mass+=V;S[syn[e]][cls[e]]+=V;
 }
 assert(mass===4n*M**9n,"normalization");
 let diff=0n;
 for(let s=0;s<256;s++){
   const id=best[s][0], c=S[s][id];assert(S[s].every(v=>v<=c),"wrong Bayes class");
   const rq=B[s][id].reduce((z,c,w)=>z+4n*BigInt(c)*q**BigInt(9-w)*x**BigInt(w),0n);
   diff+=rq-c;
 }
 assert(diff===4n*(24160n*M*x**8n-6144n*x**9n),"wrong exact excess");
}
console.log(JSON.stringify({orbits:keys.length,packedRows:R.length,primalValue:24160,dualValue:24160,iidSubtraction:6144,minIidGapTimes4:min1,minLeastFavorableGapTimes4:min2}));
