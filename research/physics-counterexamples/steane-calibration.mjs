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

function ok(p,msg){if(!p)throw Error(msg);}
function eq(a,b){ok(JSON.stringify(a)===JSON.stringify(b),JSON.stringify({a,b}));}
ok(stab.length===6&&new Set(SID).size===64,"generator independence");
ok(stab.every(a=>stab.every(b=>!pair(a,b))),"commuting stabilizer");
ok(stab.every(a=>input(a)===0),"logical axes must commute with checks");
eq(best.reduce((A,b)=>(A[b.length]=(A[b.length]??0)+1,A),{}),{1:22,3:42});
const gap={};
const riskTimes3=Array(8).fill(0);
for(let s=0;s<64;s++)for(let l=0;l<4;l++){
 const is=best[s].includes(l);
 const mul=is?3-3/best[s].length:3;
 for(let w=0;w<8;w++)riskTimes3[w]+=mul*B[s][l][w];
 if(!is){
  const d=B[s][best[s][0]].map((v,i)=>v-B[s][l][i]);
  gap[d]=(gap[d]??0)+1;
 }
}
eq(gap,{"1,0,0,-7,21,-42,42,-15":3,"0,1,-3,4,-2,-3,5,-2":21,"0,1,0,1,-8,3,8,-5":42,"0,0,1,-1,-2,2,1,-1":42});
eq(riskTimes3,[0,0,441,2079,6678,11466,11025,5175]);
const hist={};let sum=0,witness=null;
for(const a of full){
 const D=count(a);
 ok(D.every(x=>x.reduce((a,b)=>a+b)===0),"syndrome changed");
 const c=D.reduce((acc,x,s)=>acc+best[s].reduce((a,l)=>a+x[l]*3/best[s].length,0),0);
 hist[c]=(hist[c]??0)+1;sum+=c;
 if(a===5599)witness=D.reduce((a,x,s)=>a-x[best[s][0]],0);
}
eq(hist,{12:1428,24:378,36:168,48:168,72:42,144:3});
eq(sum,43776);eq(witness,18);
const evalP=(a,z)=>a.reduce((s,x)=>s*z+BigInt(x),0n);
const G=Object.keys(gap).map(v=>v.split(",").map(Number));
eq(G.map(g=>Number(evalP(g,-3n))),[-3840,1792,1024,-256]);
const degree=7;
function shift(a,k){
 let r=[0];for(const x of a){const t=[...r.map(x=>k*x),0];r.forEach((x,i)=>t[i+1]+=x);t[0]+=x;r=t;}
 return r.slice(0,degree+1);
}
ok(G.every(g=>shift(g,3).slice(1).every(x=>x>=0)),"gap monotonicity");
const valHalf=(g,z)=>g.reduce((s,x,i)=>s*BigInt(z)+BigInt(x)*2n**BigInt(i),0n);
ok(valHalf(G[1],7)<1792n*128n&&evalP(G[1],4n)>1792n,"transition bracket");
ok(G.every((g,i)=>i===1||valHalf(g,7)>evalP(g,-3n)*128n),"other choices still dominated");

let checks=0;
for(let d=7;d<=30;d++)for(let j=1;7*j<=d;j++){
 const q=BigInt(d-3*j),x=BigInt(j);
 const mass=Array.from({length:64},()=>Array(4).fill(0n));
 const M=words.map(e=>q**BigInt(7-W[e])*x**BigInt(W[e]));
 const P=M.map((v,e)=>v-x**7n*(-3n)**BigInt(7-W[e]));
 for(const e of words){ok(P[e]>=0n,"negative least favorable atom");mass[SID[e]][LID[e]]+=P[e];}
 for(const [s,b] of mass.entries())ok(b.every(v=>v<=b[best[s][0]])&&best[s].every(l=>b[l]===b[best[s][0]]),"not Bayes");
 const success3=mass.reduce((acc,b,s)=>acc+best[s].reduce((a,l)=>a+BigInt(3/best[s].length)*b[l],0n),0n);
 const den=BigInt(d)**7n, rq=riskTimes3.reduce((t,c,w)=>t+BigInt(c)*q**BigInt(7-w)*x**BigInt(w),0n);
 ok(3n*den-success3===rq+43776n*x**7n,"wrong minimax gain");
 checks++;
}
console.log(JSON.stringify({physicalWords:words.length,tensorCubes:full.length,rationalRates:checks,coefficient:sum/3,witness}));
