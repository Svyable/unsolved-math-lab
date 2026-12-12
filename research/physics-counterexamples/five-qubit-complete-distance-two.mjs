// Exact QN-16 continuation and endpoint certificate.
const req=(ok,label)=>{if(!ok)throw Error(label);};
const n=5,L=16;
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


const low=[[0],[0],[3],[0],[2],[2],[3],[3],[0],[0],[3],[0],[3],[3],[0,2],[1,3]];

const U=new Map(Array.from([3,8,22,33,43,61,91,93,104,210],i=>[i,[18n,6n]]));
for(const [i,a,b] of [[54,-3,15],[75,-9,53],[78,15,-35],[85,-18,90],[99,-9,77],
  [109,6,-6],[116,3,-7],[128,-12,76],[132,-21,97],[135,9,3],[138,-3,15],
  [140,3,-7],[143,3,25],[144,-3,15],[151,-27,111],[176,-21,113],[193,-24,120],[197,3,25]])
  U.set(i,[BigInt(b),BigInt(a)]);
const ps=()=>Array(6).fill(0n);
const score=(D,decoder)=>decoder.reduce((total,ls,s)=>
  total+(4n/BigInt(ls.length))*ls.reduce((z,l)=>z+D[s][l],0n),0n);
const atoms=errs.map(e=>{const p=ps();p[e.j]=6n;return p;});
const nominal=Array.from({length:64},(_,i)=>B.map(bb=>6n*bb[i>>2][i&3]));
const classes=nominal.map(p=>[...p]);
const hist=Array.from({length:6},()=>[0n,0n]);
const F=[-129n,2n,0n,-2n,1n,0n];
const sig=p=>p.join();
const subtract=(p,q)=>p.map((c,j)=>c-q[j]);
const pair=[[32,33],[36,37]];
const dual=ps();
for(const [l,r] of pair)for(let k=0;k<=5;k++)dual[k]+=B[k][l>>2][l&3]-B[k][r>>2][r&3];
let totalCoeff=0n;
for(const [i,a] of fword.entries()){
  const D=zero(),[c,d]=U.get(i)??[0n,0n];
  req(20n*c+79n*d>=0n&&c+4n*d>=0n,"nonnegative cube "+i);
  for(const h of anti(a)){hist[h][0]+=c;hist[h][1]+=d;}
  for(const [j,e] of errs.entries()){
    const k=coeff(a,e);atoms[j][0]+=(c-6n)*k;atoms[j][1]+=d*k;D[e.s][e.l]+=k;
  }
  const z=score(D,low);
  req(z>=0n&&z*c===0n&&z*d===0n,"decoder saturation "+i);
  totalCoeff+=z;
  let aPair=0n;
  for(const [l,r] of pair)aPair+=D[l>>2][l&3]-D[r>>2][r&3];
  dual[0]-=aPair;
  if(z===0n)req(aPair===0n,"endpoint dual coefficient "+i);
  for(let s=0;s<L;s++)for(let l=0;l<4;l++){
    classes[4*s+l][0]+=(c-6n)*D[s][l];classes[4*s+l][1]+=d*D[s][l];
  }
}
req(sig(dual)===sig(F),"endpoint polynomial");
req(pair.every(([l,r])=>low[l>>2].includes(l&3)&&(l>>2)===(r>>2)),"both are required Bayes comparisons");
req(hist.every(([a,b])=>a===192n&&b===0n),"all six calibration histograms");
req(totalCoeff===512n,"128 net success deficit");
req(B.map(bb=>score(bb,pref)-score(bb,low)).join()==="-12,16,8,-16,4,0","nominal difference polynomial");
const choose=(n,k)=>k<0||k>n?0n:k===0?1n:choose(n-1,k-1)*BigInt(n)/BigInt(k);
// Clear denominators after t=(79+80z)/(20(1+z)).
const T=(j,i)=>20n**BigInt(5-j)*Array.from({length:j+1},(_,k)=>
  choose(j,k)*79n**BigInt(j-k)*80n**BigInt(k)*choose(5-j,i-k)).reduce((a,b)=>a+b,0n);
const coeffAt=(p,i)=>p.reduce((s,c,j)=>s+c*T(j,i),0n);
const nonneg=p=>p.every((_,i)=>coeffAt(p,i)>=0n);
req(coeffAt(F,0)<0n&&coeffAt(F,5)>0n,"root bracket");
req(atoms.every(nonneg),"all physical atom inequalities");
function checkBayes(rows,dec,allowRoot){
 let count=0,root=0;
 for(let s=0;s<L;s++)for(const l of dec[s])for(let r=0;r<4;r++){
  const p=subtract(rows[4*s+l],rows[4*s+r]);
  if(allowRoot&&sig(p)===sig(F.map(x=>6n*x)))root++;
  else req(nonneg(p),"Bayes class "+s+"/"+l+"/"+r);
  count++;
 }
 return [count,root];
}
const checks=[checkBayes(nominal,pref,false),checkBayes(classes,low,true)];
req(checks[1][1]===1,"single root face");

const eq=[0,0,0,0,2,2,1,2,1,1,0,0,3,3,1,2].map(l=>[l]);
const g=[-1n,2n,0n,-2n,1n,0n];
const tot=[...new Set(fword.map(a=>{const D=zero();for(const e of errs)D[e.s][e.l]+=coeff(a,e);return score(D,eq)}))];
req(tot.length===1&&tot[0]===0n,"equalizer identity");
const mulAff=(p,c,d)=>p.map((x,k)=>x*c+(p[k-1]??0n)*d);
const lAtoms=atoms.map((p,i)=>{let k=errs[i].j;let out=mulAff(g,p[0]-(k===0?6n:0n),p[1]-(k===1?6n:0n));out[k]+=768n;return out});
const lBins=classes.map((p,i)=>{let out=mulAff(g,p[0]-nominal[i][0],p[1]-nominal[i][1]);return out.map((x,k)=>x+128n*nominal[i][k]);});
const polyU=fword.map((_,i)=>{const [c,d]=U.get(i)??[0n,0n];let p=mulAff(g,c-6n,d);p[0]+=768n;return p});
function ratNN(p,a,b,d){
  return p.every((_,i)=>p.reduce((s,c,j)=>s+c*d**BigInt(5-j)*Array.from({length:j+1},(_,k)=>choose(j,k)*a**BigInt(j-k)*b**BigInt(k)*choose(5-j,i-k)).reduce((a,b)=>a+b,0n),0n)>=0n);
}
const gb=lBins.flatMap((_,i)=>i%4===eq[i>>2][0]?[0,1,2,3].map(r=>subtract(lBins[i],lBins[(i>>2)*4+r])):[]);
const nq=nominal.flatMap((_,i)=>pref[i>>2].includes(i%4)?[0,1,2,3].map(r=>subtract(nominal[i],nominal[(i>>2)*4+r])):[]);

const allowed=(p)=>sig(p)===sig(F.map(x=>-6n*x))||sig(p)===sig([0n,...F.slice(0,5).map(x=>-6n*x)]);
req(coeffAt(F,0)<0n,"lower root bracket");
const ev=(p,a,d)=>p.reduce((v,c,k)=>v+c*a**BigInt(k)*d**BigInt(5-k),0n);
req(ev(F,99n,25n)>0n,"upper root bracket");
let rootAtoms=0,rootCubes=0;
for(const p of lAtoms)if(allowed(p))rootAtoms++;else req(ratNN(p,25n,99n,25n),"equalizer atom");
for(const p of polyU)if(allowed(p))rootCubes++;else req(ratNN(p,25n,99n,25n),"equalizer cube");
req(gb.every(p=>ratNN(p,1n,4n,1n)),"equalizer optimal at blended witness");
req(hist.every(([c,d])=>c===192n&&d===0n),"blended law preserves the six histograms");
// The all-one cochain is iid; independently check its six histogram sums.
req(Array.from({length:6},(_,i)=>fword.filter(a=>anti(a).includes(i)).length).every(k=>k===32),"iid calibration");
const prefBelow=pref.map((ls,s)=>s===9?[0,1]:ls);
const nChecks=(D,a,b)=>D.reduce((count,ls,s)=>{
  for(const l of ls)for(let r=0;r<4;r++)req(ratNN(subtract(nominal[4*s+l],nominal[4*s+r]),a,b,1n),"iid class "+s+"/"+l+"/"+r);
  return count+4*ls.length;
},0);
const nUpper=nChecks(pref,3n,4n),nLower=nChecks(prefBelow,1n,3n);
const diff=D=>B.map(bb=>{const v=score(bb,D)-score(bb,eq);req(v%4n===0n,"integer iid comparison");return v/4n;});
req(sig(diff(prefBelow))===sig(g),"iid excess below 3");
req(sig(diff(pref))===sig([ -4n,6n,2n,-6n,2n,0n]),"iid excess above 3");
console.log(JSON.stringify({rootBracket:["79/20","99/25"],atoms:atoms.length,cubes:fword.length,bayesChecks:checks,
  affineWitnessSupport:U.size,endpointPolynomial:"t^4-2t^3+2t-129",equalizerChecks:gb.length,
  rootAtoms,rootCubes,nominalChecks:[nLower,nUpper],equalizerExcess:["(t-1)^3(t+1)","2t^4-6t^3+2t^2+6t-4"]}));
