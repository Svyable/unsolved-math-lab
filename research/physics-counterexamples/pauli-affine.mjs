// Integer replay of the five-qubit joint syndrome and marginal certificate.
const encode=s=>[...s].reduce((a,x,i)=>a|({"I":0,"X":1,"Z":2,"Y":3}[x]<<(2*i)),0);
const sym=(u,v)=>{
 let p=0;
 for(let i=0;i<5;i++){const x=(u>>(2*i))&3,y=(v>>(2*i))&3;p^=((x&1)&(y>>1))^((x>>1)&(y&1));}
 return p;
};
const weight=x=>Array.from({length:5},(_,i)=>(x>>(2*i))&3).filter(Boolean).length;
const gen=["XZZXI","IXZZX","XIXZZ","ZXIXZ"].map(encode);
const logic=["XXXXX","ZZZZZ"].map(encode);
const span=a=>{let s=new Set([0]);for(const x of a)for(const y of [...s])s.add(x^y);return s;};
const label=(e,a)=>a.reduce((s,x,i)=>s|(sym(e,x)<<i),0);
const eq=(b,msg)=>{if(!b)throw Error(msg);};
const S=span(gen),W=span(logic);
eq(S.size===16&&W.size===4&&span([...S,...W]).size===64,"ranks");
eq([...S].every(u=>[...S,...W].every(v=>!sym(u,v))),"commutation");
eq([...W].every(v=>!v||weight(v)===5)&&sym(...logic)===1,"logical markers");
const table=Array.from({length:4},()=>Array(16).fill(0));
const projections=Array.from({length:4},()=>Array.from({length:5},()=>new Set()));
const cosets=new Map;
let dist=5;
for(let e=0;e<1024;e++){
 const i=label(e,gen),j=label(e,logic);table[j][i]++;
 if(i===0&&!S.has(e))dist=Math.min(dist,weight(e));
 for(let q=0;q<5;q++){
  const low=(1<<(2*q))-1;
  projections[j][q].add((e&low)|((e>>(2*q+2))<<(2*q)));
 }
 const k=i*4+j; if(!cosets.has(k))cosets.set(k,e);
 eq(S.has(e^cosets.get(k)),"not a stabilizer coset");
}
eq(dist===3&&cosets.size===64,"code distance or cosets");
eq(table.every(a=>a.every(n=>n===16)),"syndrome support");
eq(projections.every(a=>a.every(s=>s.size===256)),"all four-site Pauli marginals");
// Mixed family with epsilon=P/Q: denominator 16Q per syndrome/label bin.
let checks=0;
for(let Q=2n;Q<=64n;Q++)for(let P=0n;P<=Q;P++){
 let oracleWorst=0n, scores=[];
 for(let a=0;a<4;a++){
  let oracleOK=0n, value=0n;
  for(let s=0;s<16;s++){
   const masses=Array.from({length:4},(_,l)=>(l===a?P:0n)+(s===0&&l===0?16n*(Q-P):0n));
   const w=s===0?[60n,0n,0n,0n]:[12n,16n,16n,16n];
   oracleOK+=masses.reduce((m,k)=>m>k?m:k,0n);
   value+=masses.reduce((z,k,l)=>z+k*w[l],0n);
  }
  if(16n*Q-oracleOK>oracleWorst)oracleWorst=16n*Q-oracleOK;
  scores.push(value);
 }
 eq(oracleWorst===(P<16n*(Q-P)?P:16n*(Q-P)),"oracle risk");
 eq(scores.every(v=>v===960n*Q-720n*P),"proposed recovery");
 let mixedOK=0n;
 for(let s=0;s<16;s++)mixedOK+=(s===0?64n*(Q-P):0n)+P;
 eq(64n*Q-mixedOK===48n*P,"mixture lower bound");
 checks++;
}
console.log({physicalErrors:1024,syndromeLogicalBins:64,properFourSiteTables:20,mixedRationalCases:checks,distance:dist});
