// QN-05: exact finite certificates, no dependencies.
function eq(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({a,b}));}
const words=Array.from({length:1024},(_,e)=>e);
const sites=[0,1,2,3,4], at=(e,i)=>(e>>(2*i))&3;
const wt=e=>sites.filter(i=>at(e,i)).length;
const sign=e=>wt(e)%2?1:-1;
const encode=s=>sites.reduce((v,i)=>v|("IXZY".indexOf(s[i])<<(2*i)),0);
const pair=(a,b)=>sites.reduce((v,i)=>v^Number(at(a,i)*at(b,i)!==0&&at(a,i)!==at(b,i)),0);
const gens=["XZZXI","IXZZX","XIXZZ","ZXIXZ"].map(encode);
const syn=e=>gens.reduce((v,g,i)=>v|(pair(e,g)<<i),0);
const reps=words.filter(e=>wt(e)<=1);
eq(new Set(reps.map(syn)).size,16);
const rep=Array.from({length:16},(_,s)=>reps.find(e=>syn(e)===s));
const axes=["XXXXX","ZZZZZ"].map(encode);
const cls=e=>axes.reduce((v,g,i)=>v|(pair(e^rep[syn(e)],g)<<i),0);
const bySyn=Array.from({length:16},(_,s)=>words.filter(e=>syn(e)===s));
const bins=Array.from({length:16},()=>Array.from({length:4},()=>Array(6).fill(0)));
const failures=Array(6).fill(0);
for(const e of words){bins[syn(e)][cls(e)][wt(e)]++;if(cls(e))failures[wt(e)]++;}
eq(failures,[0,0,90,210,270,198]);
for(let j=0;j<16;j++)for(let l=1;l<=3;l++){
  eq(bins[j][0].map((v,w)=>v-bins[j][l][w]),
    j===0?[1,0,0,-10,15,-6]:[0,1,-2,0,2,-1]);
}
const full=words.filter(e=>wt(e)===5);
const partial=words.filter(e=>wt(e)===4);
const drop=(e,i)=>e&~(3<<(2*i));
const coeff=new Map();
const hist={4:0,8:0};
for(const a of full){
  let c=0;const d=Array(16).fill(0);
  const mass=Array.from({length:16},()=>Array(4).fill(0));
  for(let mask=0;mask<32;mask++){
    const e=sites.reduce((x,i)=>x|((mask>>i&1)?at(a,i)<<(2*i):0),0);
    if(cls(e))c-=sign(e);
    d[syn(e)]+=sign(e);mass[syn(e)][cls(e)]+=sign(e);
  }
  eq(d,Array(16).fill(0));
  if (4*mass[0][0]!==-c) throw Error("neutral decoder certificate");
  for(let j=0;j<16;j++)for(let l=1;l<=3;l++)
    if(mass[j][0]-mass[j][l] < (j===0?-4:-2))throw Error("uniform dominance bound");
  hist[c]++;coeff.set(a,c);
}
eq(hist,{4:198,8:45});
const weight=new Map();const count={0:0,1:0,3:0};
for(const b of partial){
  const i=sites.find(i=>at(b,i)===0);
  const n=[1,2,3].filter(x=>coeff.get(b|(x<<(2*i)))===8).length;
  count[n]++;weight.set(b,n===3?24:4); // five times each dual weight
}
eq(count,{0:210,1:180,3:15});
eq([...weight.values()].reduce((a,b)=>a+b,0),1920);
for(const a of full)eq(sites.reduce((t,i)=>t+weight.get(drop(a,i)),0),5*coeff.get(a));


let checked=0,hard=0,balanced=0;
for(let d=4;d<=32;d++)for(let i=1;4*i<=d;i++){
 const x=BigInt(i),q=BigInt(d-3*i),w=q-x;
 // We scale all masses by 128*d^5. The perturbation has numerator -min(128*x^5, x*(q-x)^3*(q+x)).
 const poly=w**3n*(q+x), cap=128n*x**4n;
 const v=poly<cap?poly:cap;
 if(poly>=cap)hard++;else balanced++;
 const Q=words.map(e=>128n*q**BigInt(5-wt(e))*x**BigInt(wt(e)));
 const P=Q.map((a,e)=>a-x*v*(-3n)**BigInt(5-wt(e)));
 const cs=Array.from({length:16},()=>Array(4).fill(0n));
 for(const e of words){if(P[e]<0n)throw Error("negative");cs[syn(e)][cls(e)]+=P[e];}
 for(const j of sites)for(const e of words.filter(e=>at(e,j)===0)){
  let a=0n;for(let k=0;k<4;k++){const u=e|(k<<(2*j));a+=P[u]-Q[u];}
  if(a)throw Error("marginal error");
 }
 let risk=0n;
 for(const [j,b] of cs.entries()){
  if(b.some(y=>y>b[0]))throw Error("not Bayes");
  if(j&&poly<=cap&&b.some(y=>y!==b[0]))throw Error("not tied");
  risk+=b.slice(1).reduce((a,y)=>a+y,0n);
 }
 const prior=words.filter(cls).reduce((a,e)=>a+Q[e],0n);
 if(risk!==prior+1152n*x*v)throw Error("minimax formula");
 checked++;
}
console.log(JSON.stringify({words:words.length,cubes:full.length,checked,hard,balanced}));
