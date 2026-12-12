const n=7, sites=Array.from({length:n},(_,i)=>i),
words=Array.from({length:4**n},(_,i)=>i),at=(e,i)=>e>>(2*i)&3,
wt=e=>sites.reduce((w,i)=>w+!!at(e,i),0),
full=words.filter(e=>wt(e)===n),sign=e=>wt(e)%2?1:-1;
const H=[1,2,4].map(a=>sites.reduce((e,i)=>e|(((i+1)&a?1:0)<<(2*i)),0));
const stab=[...H,...H.map(a=>a<<1)];
const pair=(a,b)=>sites.reduce((acc,i)=>acc^Number(at(a,i)!==0&&at(b,i)!==0&&at(a,i)!==at(b,i)),0);
const syn=e=>stab.reduce((s,g,i)=>s|(pair(e,g)<<i),0);
const input=e=>pair(e,5461)+2*pair(e,10922);
const SID=words.map(syn),LID=words.map(input), W=words.map(wt);
const B=Array.from({length:64},()=>Array.from({length:4},()=>Array(8).fill(0)));
for(const e of words)B[SID[e]][LID[e]][W[e]]++;
const ranks=B.map(bin=>bin.map((b,l)=>[b,l]).sort((a,b)=>{for(let i=0;i<=7;i++)if(a[0][i]!==b[0][i])return b[0][i]-a[0][i];return 0;}));
const best=ranks.map(r=>r.filter(([b])=>String(b)===String(r[0][0])).map(([,l])=>l));
function count(a){
 const d=Array.from({length:64},()=>Array(4).fill(0));
 for(let m=0;m<128;m++){
  let e=0;for(const i of sites)if((m>>i)&1)e|=a&(3<<(2*i));
  d[SID[e]][LID[e]]+=sign(e);
 }
 return d;
}


function eq(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({a,b}));}
// Site permutation is multiplication by t in GF(2)[t]/(t^3+t+1).
const mulT=x=>((x<<1)^((x&4)?11:0))&7;
const perm=e=>sites.reduce((a,i)=>a|(at(e,i)<<(2*(mulT(i+1)-1))),0);
const sig=Array(64).fill(-1);
for(const e of words){
 const s=SID[e],t=syn(perm(e));
 if(sig[s]!==-1&&sig[s]!==t)throw Error("not a syndrome permutation");
 sig[s]=t;
}
const orbits=[];
for(let s=10;s<=15;s++){
 const o=[];let t=s;do{o.push(t);t=sig[t];}while(t!==s);
 eq(o.length,7);orbits.push(o);
}
eq(new Set(orbits.flat()).size,42);
const labels=[3,3,2,2,1,1];
const P=best.map(b=>b[0]);
for(const [i,o] of orbits.entries())for(const s of o){
 if(best[s].length!==3||!best[s].includes(labels[i]))throw Error("not an iid-optimal tie choice");
 eq(best[s],best[o[0]]);P[s]=labels[i];
}
const acc=Array.from({length:64},()=>Array(4).fill(0));
const hist={};
const mats=[];
const ref=[];
for(const a of full){
 const d=count(a);
 const unif=best.reduce((u,b,s)=>u+b.reduce((v,l)=>v+d[s][l],0)*3/b.length,0);
 const hard=P.reduce((u,l,s)=>u+d[s][l],0);
 eq(3*hard,unif);
 hist[hard]=(hist[hard]??0)+1;ref.push(unif);
 if(unif===12)for(let i=0;i<64;i++)for(let l=0;l<4;l++)acc[i][l]+=d[i][l];
 const fixed=best.reduce((v,b,s)=>v+(b.length===1?d[s][b[0]]:0),0);
 mats.push([fixed,orbits.map(o=>best[o[0]].map(l=>o.reduce((v,s)=>v+d[s][l],0)))]);
}
eq(hist,{4:1428,8:378,12:168,16:168,24:42,48:3});
for(let s=0;s<64;s++)for(const l of best[s])eq(acc[s][l],acc[s][best[s][0]]);
eq(best.reduce((v,b,s)=>v+acc[s][b[0]],0),5712);
let feasible=0,exact=0;
for(let k=0;k<729;k++){
 const p=orbits.map((_,i)=>Math.floor(k/3**i)%3);
 const v=mats.map(([f,A])=>f+A.reduce((s,b,i)=>s+b[p[i]],0));
 if(v.every(x=>x>=0))feasible++;
 if(v.every((x,i)=>3*x===ref[i]))exact++;
}
eq([feasible,exact],[510,90]);
console.log(JSON.stringify({words:words.length,cubes:full.length,cyclicPolicies:729,feasible,exact,hist}));
