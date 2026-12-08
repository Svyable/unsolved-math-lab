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

// Uses integer arithmetic only. The [6,13] endpoint data are 2*u at endpoints;
// the [5,6] law is u(t)=u0 + t*u1 below.
const choose=(n,k)=>k<0||k>n?0n:k===0?1n:choose(n-1,k-1)*BigInt(n)/BigInt(k);
const T=(a,b,j,i)=>Array.from({length:j+1},(_,k)=>
  choose(j,k)*a**BigInt(j-k)*b**BigInt(k)*choose(5-j,i-k)).reduce((u,v)=>u+v,0n);
const nonnegative=(p,a,b)=>p.every((_,i)=>p.reduce((s,c,j)=>s+c*T(a,b,j,i),0n)>=0n);
const low=[[0],[0],[3],[0],[2],[2],[3],[3],[0],[0],[3],[0],[3],[3],[0,2],[1,3]];
const qpoly=[-179n,-12n,2n,-4n,1n,0n];
req(qpoly.reduce((s,c,j)=>s+c*5n**BigInt(j),0n)===-64n,"Q(5)");
req(qpoly.reduce((s,c,j)=>s+c*6n**BigInt(j),0n)===253n,"Q(6)");
const derivative=qpoly.slice(1).map((c,j)=>c*BigInt(j+1)).concat([0n]);
req(nonnegative(derivative,5n,6n)&&derivative.reduce((s,c,j)=>s+c*5n**BigInt(j),0n)>0n,
    "Q is strictly increasing");
const U6={4:9,5:9,6:18,12:5,13:9,21:11,23:7,30:18,34:2,35:2,42:12,43:6,
  51:6,78:12,84:18,94:9,104:11,114:18,124:12,134:18,135:8,136:6};
const U13=new Set([6,13,23,30,43,84,114,134]);
const rising=new Set([3,7,13,23,32,33,43,53,86,93,116,123]),falling=new Set([15,48,135]);
const lowLaw=i=>rising.has(i)?[3n,1n]:falling.has(i)?[23n,-3n]:[0n,0n];
const hiLaw=i=>{
 const a=BigInt(U6[i]??0),b=U13.has(i)?32n:0n;
 // 14 u(t) = (13-t) 2u(6) + (t-6) 2u(13).
 return [13n*a-6n*b,b-a];
};
const dual=[106,123,174,191,585,600,653,668];
req(dual.every(i=>errs[i].j===1),"one identity");
const ps=()=>Array(6).fill(0n);
const add=(p,j,v)=>{p[j]+=v;};
const score=(D,choices)=>choices.reduce((u,ls,s)=>u+ls.reduce((v,l)=>v+D[s][l],0n)*(4n/BigInt(ls.length)),0n);
let baseDiff=ps(), cubeSum=0n, lowObstruction=0n;
for(let j=0;j<=5;j++)baseDiff[j]=score(B[j],pref)-score(B[j],low);
req(baseDiff.join(",")==="-12,16,8,-16,4,0","nominal loss difference, scaled by 4");
const laws=[{s:1n,fn:lowLaw,a:5n,b:6n},{s:14n,fn:hiLaw,a:6n,b:13n}];
for(const F of laws){
 F.atom=errs.map(e=>{const z=ps();add(z,e.j,F.s);return z;});
 F.cl=Array.from({length:64},(_,i)=>B.map(bb=>F.s*bb[i>>2][i&3]));
 F.hist=Array.from({length:6},()=>[0n,0n]);
 F.obj=[0n,0n];
}
for(const [i,a] of fword.entries()){
 const D=zero();
 for(const e of errs)D[e.s][e.l]+=coeff(a,e);
 const c=-score(D,pref);
 req(c%4n===0n,"integer nominal coefficient");
 const lowc=score(D,low);
 const W=dual.reduce((s,j)=>s-coeff(a,errs[j]),0n);
 const H=anti(a).reduce((s,j)=>s+(j<2?1n:-1n),0n);
 req(c<=4n*(2n*W+H)&&lowc>=0n,"two decoder upper certificates");
 cubeSum+=c;lowObstruction+=lowc;
 for(const F of laws){
  const [u,v]=F.fn(i);
  req(u+F.a*v>=0n&&u+F.b*v>=0n,"cube nonnegative");
  if(F.a===5n)req(lowc*u===0n&&lowc*v===0n,"low complementary slackness");
  for(const j of anti(a)){F.hist[j][0]+=u;F.hist[j][1]+=v;}
  F.obj[0]+=c*(u-F.s);F.obj[1]+=c*v;
  for(const [k,e] of errs.entries()){const m=coeff(a,e);F.atom[k][0]+=(u-F.s)*m;F.atom[k][1]+=v*m;}
  for(let s=0;s<L;s++)for(let l=0;l<4;l++){
    F.cl[4*s+l][0]+=(u-F.s)*D[s][l];
    F.cl[4*s+l][1]+=v*D[s][l];
  }
 }
}
req(cubeSum===-1280n&&lowObstruction===512n,"objective offsets");
const checkBayes=(classes,choices,a,b,side)=>{
 let exceptions=0;
 for(let s=0;s<L;s++)for(const l of choices[s])for(let r=0;r<4;r++){
  const p=classes[4*s+l].map((c,i)=>c-classes[4*s+r][i]);
  if(nonnegative(p,a,b))continue;
  req(side!==0n&&p[4]*side>0n&&p.every((c,j)=>c===p[4]*qpoly[j]),"Bayes gap "+s+"/"+l+"/"+r);
  exceptions++;
 }
 return exceptions;
};
const nominal=Array.from({length:64},(_,i)=>B.map(bb=>bb[i>>2][i&3]));
checkBayes(nominal,pref,5n,13n,0n);
let special=0;
for(const F of laws){
 req(F.hist.every(([a,b])=>a===32n*F.s&&b===0n),"histograms");
 req(F.obj[0]===1216n*F.s&&F.obj[1]===64n*F.s,"affine objective");
 req(F.atom.every(p=>nonnegative(p,F.a,F.b)),"all physical atoms");
 if(F.a===5n){
  special+=checkBayes(F.cl,low,5n,6n,-1n);
  special+=checkBayes(F.cl,pref,5n,6n,1n);
 }else checkBayes(F.cl,pref,6n,13n,0n);
}
req(special>0,"active root comparisons");
console.log(JSON.stringify({atoms:errs.length,cubes:fword.length,rootGaps:special,
 certifiedRatio:[5,13],low:"t^4-4t^3+2t^2+4t+125",high:"304+16t"}));
