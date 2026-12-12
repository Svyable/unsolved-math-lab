// QN-12: integer certificate, valid on the entire real interval t >= 13.
const req=(ok,label)=>{if(!ok)throw Error(label);};
const n=5,L=16,at=13n;
const paulis="IXZY",words=(base,count,shift)=>Array.from({length:count},(_,j)=>
  Array.from({length:n},(_,i)=>Math.floor(j/base**i)%base+shift));
const G=["ZIYIZ","IXIYI","XIXII","IZXXX"].map(s=>Array.from(s,c=>paulis.indexOf(c)));
const axes=["IIXYY","XIXYZ"].map(s=>Array.from(s,c=>paulis.indexOf(c)));
const local=(a,b)=>a!==0&&b!==0&&a!==b;
const sym=(a,b)=>a.reduce((z,s,i)=>z^+local(s,b[i]),0);
const bins=(a,gen)=>gen.reduce((z,g,i)=>z|(sym(a,g)<<i),0);
const stab=Array.from({length:16},(_,j)=>G.reduce((e,g,i)=>j>>i&1?e.map((x,k)=>x^g[k]):e,Array(n).fill(0)));
req(new Set(stab.map(a=>a.join(""))).size===16,"stabilizer rank");
req(G.every(g=>[...G,...axes].every(a=>!sym(a,g)))&&sym(...axes),"axes");
const full=stab.filter(g=>g.every(x=>x!==0));
req(full.length===6,"full support census");
const pword=words(4,4**n,0), fword=words(3,3**n,1);
const errs=pword.map(e=>({letters:e,j:e.filter(x=>!x).length,s:bins(e,G),l:bins(e,axes)}));
req(Math.min(...errs.filter(e=>e.s===0&&e.l).map(e=>n-e.j))===2,"distance");
const zero=()=>Array.from({length:L},()=>Array.from({length:4},()=>0n));
const B=Array.from({length:n+1},zero);
for(const e of errs)B[e.j][e.s][e.l]++;
const cmp=(s,l,r)=>{for(let j=n;j>=0;j--){const d=B[j][s][l]-B[j][s][r];if(d)return d>0n?1:-1;}return 0;};
const pref=Array.from({length:L},(_,s)=>[0,1,2,3].filter(l=>[0,1,2,3].every(r=>cmp(s,l,r)>=0)));
const coeff=(a,e)=>e.letters.every((x,i)=>x===0||x===a[i])?(e.j%2?-1n:1n):0n;
const anti=a=>full.flatMap((g,h)=>a.every((x,i)=>local(x,g[i]))?[h]:[]);
const support=new Set([7,13,15,23,30,53,84,107,114,124,129]); let wi=0; const delta=zero(),h=Array(full.length).fill(0n);
const atoms=Array(errs.length).fill(0n);let offset=0n,cost=0n,positives=0;
for(const a of fword){
 const D=zero();for(const e of errs)D[e.s][e.l]+=coeff(a,e);
 let scaledCost=0n;
 for(let s=0;s<L;s++){
  const nom=pref[s].reduce((z,l)=>z+D[s][l],0n), den=BigInt(pref[s].length);
  req(4n%den===0n,"unexpected tie size");scaledCost-=nom*(4n/den);
 }
 req(scaledCost%4n===0n,"nonintegral total cube cost");
 const c=scaledCost/4n,hits=anti(a),m=BigInt(hits.length);
 req(c<=m,"histogram upper certificate");
 offset+=c;
 const u=support.has(wi++)?16n:0n;
 if(u){positives++;req(c===m,"positive witness support");}
 for(const i of hits)h[i]+=u;
 cost+=c*(u-1n);
 for(let i=0;i<errs.length;i++)atoms[i]+=(u-1n)*coeff(a,errs[i]);
 for(let s=0;s<L;s++)for(let l=0;l<4;l++)delta[s][l]+=(u-1n)*D[s][l];
}
req(positives===11&&offset===-320n&&cost===512n&&h.every(x=>x===32n),"exact objective");
req(errs.every((e,i)=>at**BigInt(e.j)+atoms[i]>=0n),"physical atom");
const choose=(n,k)=>k===0?1n:k>n?0n:choose(n-1,k-1)*BigInt(n)/BigInt(k);
for(const P of [zero(),delta])for(let s=0;s<L;s++)for(const l of pref[s])for(let r=0;r<4;r++){
 const pol=B.map((b,j)=>b[s][l]-b[s][r]+(j===0?P[s][l]-P[s][r]:0n));
 for(let i=0;i<=n;i++)req(pol.reduce((v,a,j)=>j<i?v:v+a*choose(j,i)*at**BigInt(j-i),0n)>=0n,"Bayes comparison");
}
const base=B.map(b=>b.reduce((z,x,s)=>z+x[pref[s][0]],0n)).reverse().map(Number);
req(base.join(",")==="1,11,22,54,97,71","reference polynomial");
console.log(JSON.stringify({physicalAtoms:errs.length,fullCubes:fword.length,syndromeEquations:h.map(Number),positiveCubes:positives,referenceCoefficients:base,exactExcessCoefficient:Number(cost),minimumRatio:Number(at)}));
