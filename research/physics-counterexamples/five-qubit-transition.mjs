// QN-13: exact rational affine certificate on 10 <= t <= 13.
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
const support=new Set([7,13,15,23,30,53,84,107,114,124,129]); let wi=0; 
const choose=(n,k)=>k===0?1n:k>n?0n:choose(n-1,k-1)*BigInt(n)/BigInt(k);
const polzero=()=>Array(n+1).fill(0n);
const atom=Array.from({length:errs.length},polzero);
const hist=Array.from({length:6},()=>[0n,0n]);
const classDelta=Array.from({length:64},polzero);
// v=t-10. Rows store u(10) plus a slope times v.
const rising=new Set([6,30,43,114]), halfRising=new Set([53,84,94,104]);
const falling=new Set([4,5]), halfFalling=new Set([33,34,42,116,124,132]);
const affine=i=>rising.has(i)?[10n,2n]:halfRising.has(i)?[13n,1n]:
  falling.has(i)?[6n,-2n]:halfFalling.has(i)?[3n,-1n]:[0n,0n];
const dualAtoms=[106,123,174,191,585,600,653,668];
req(dualAtoms.every(i=>errs[i].j===1),"dual atoms have one identity");
let csum=0n,o0=0n,o1=0n;
for(const [i,a] of fword.entries()){
 const D=zero();
 for(const e of errs)D[e.s][e.l]+=coeff(a,e);
 let scaled=0n;
 for(let s=0;s<L;s++){
  const den=BigInt(pref[s].length);
  req(4n%den===0n,"ties");
  scaled-=pref[s].reduce((z,l)=>z+D[s][l],0n)*(4n/den);
 }
 req(scaled%4n===0n,"integer decoder coefficient");
 const c=scaled/4n,hits=anti(a);
 const W=dualAtoms.reduce((z,j)=>z-coeff(a,errs[j]),0n);
 const H=hits.reduce((z,j)=>z+(j<2?1n:-1n),0n);
 req(c<=2n*W+H,"global transition dual inequality");
 const [u,v]=affine(i);
 req(u>=0n&&u+3n*v>=0n,"affine cube nonnegative");
 for(const j of hits){hist[j][0]+=u;hist[j][1]+=v;}
 csum+=c; o0+=c*(u-1n); o1+=c*v;
 for(const [j,e] of errs.entries()){const m=coeff(a,e);atom[j][0]+=(u-1n)*m;atom[j][1]+=v*m;}
 for(let s=0;s<L;s++)for(let l=0;l<4;l++){const m=D[s][l];classDelta[4*s+l][0]+=(u-1n)*m;classDelta[4*s+l][1]+=v*m;}
}
req(hist.every(([a,b])=>a===32n&&b===0n),"histograms");
req(csum===-320n&&o0===464n&&o1===16n,"affine objective");
function shift10(coeff,j,m){for(let i=0;i<=j;i++)coeff[i]+=m*choose(j,i)*10n**BigInt(j-i);}
function checkInterval(pol,label){
 // v=3z/(1+z); multiply the polynomial by (1+z)^5.
 for(let k=0;k<=n;k++){
  const out=pol.reduce((sum,c,i)=>i>k?sum:sum+c*3n**BigInt(i)*choose(n-i,k-i),0n);
  req(out>=0n,label);
 }
}
for(const [i,e] of errs.entries()){
 shift10(atom[i],e.j,1n);
 checkInterval(atom[i],"atom "+i);
}
for(const P of [Array.from({length:64},polzero),classDelta])for(let s=0;s<L;s++)for(const l of pref[s])for(let r=0;r<4;r++){
 const L=4*s+l,R=4*s+r;
 const pol=P[L].map((c,i)=>c-P[R][i]);
 for(let j=0;j<=n;j++)shift10(pol,j,B[j][s][l]-B[j][s][r]);
 checkInterval(pol,"Bayes "+s+"/"+l+"/"+r);
}
console.log(JSON.stringify({atoms:errs.length,duals:fword.length,minimumRatio:10,maximumRatio:13,objectiveAt10:Number(o0),objectiveSlope:Number(o1)}));
