// Exact continuation of the low-t decoder phase on [4,5].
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
const common=new Set([3,7,13,15,23,32,33,43,48,53,86,93,116,123,135]);
const u4=i=>common.has(i)||[162,217,219].includes(i)?7n:
  [56,63,166,176].includes(i)?4n:i===234?6n:0n;
const u5=i=>common.has(i)?8n:0n;
const U=(i)=>[5n*u4(i)-4n*u5(i),u5(i)-u4(i)];
const ps=()=>Array(6).fill(0n);
const score=(D,decoder)=>decoder.reduce((total,ls,s)=>
  total+(4n/BigInt(ls.length))*ls.reduce((z,l)=>z+D[s][l],0n),0n);
const atoms=errs.map(e=>{const p=ps();p[e.j]=1n;return p;});
const nominal=Array.from({length:64},(_,i)=>B.map(bb=>bb[i>>2][i&3]));
const classes=nominal.map(p=>[...p]);
const hist=Array.from({length:6},()=>[0n,0n]);
let totalCoeff=0n;
for(const [i,a] of fword.entries()){
  const D=zero(),[c,d]=U(i);
  req(u4(i)>=0n&&u5(i)>=0n,"nonnegative endpoint cubes");
  for(const h of anti(a)){hist[h][0]+=c;hist[h][1]+=d;}
  for(const [j,e] of errs.entries()){
    const k=coeff(a,e);atoms[j][0]+=(c-1n)*k;atoms[j][1]+=d*k;D[e.s][e.l]+=k;
  }
  const z=score(D,low);
  req(z>=0n&&z*c===0n&&z*d===0n,"decoder bound and saturation at cube "+i);
  totalCoeff+=z;
  for(let s=0;s<L;s++)for(let l=0;l<4;l++){
    classes[4*s+l][0]+=(c-1n)*D[s][l];classes[4*s+l][1]+=d*D[s][l];
  }
}
req(hist.every(([a,b])=>a===32n&&b===0n),"all six calibration histograms");
req(totalCoeff===512n,"128 net success deficit");
const delta=B.map(bb=>score(bb,pref)-score(bb,low));
req(delta.join(",")==="-12,16,8,-16,4,0","nominal difference polynomial");
const choose=(n,k)=>k<0||k>n?0n:k===0?1n:choose(n-1,k-1)*BigInt(n)/BigInt(k);
const T=(j,i)=>Array.from({length:j+1},(_,k)=>
  choose(j,k)*4n**BigInt(j-k)*5n**BigInt(k)*choose(5-j,i-k)).reduce((a,b)=>a+b,0n);
const nonneg=p=>p.every((_,i)=>p.reduce((s,c,j)=>s+c*T(j,i),0n)>=0n);
req(atoms.every(nonneg),"all 1024 atom inequalities throughout the interval");
function checkBayes(rows,dec){
 let count=0;
 for(let s=0;s<L;s++)for(const l of dec[s])for(let r=0;r<4;r++){
  req(nonneg(rows[4*s+l].map((c,j)=>c-rows[4*s+r][j])),"Bayes class "+s+"/"+l+"/"+r);
  count++;
 }
 return count;
}
const checks=[checkBayes(nominal,pref),checkBayes(classes,low)];
console.log(JSON.stringify({ratioInterval:[4,5],depolarizingInterval:["3/8","3/7"],atoms:atoms.length,
  cubes:fword.length,nonzeroWitnessAt4:fword.filter((_,i)=>u4(i)!==0n).length,
  bayesChecks:checks,exactExcessOverX5:"t^4-4t^3+2t^2+4t+125"}));
