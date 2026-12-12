// Exact two-dimensional Hardy certificate. Usage: node pinned-envelope-exact.mjs n
const DIM=Number(process.argv[2]??7),Q=10n**10n,R=10n**9n,N=BigInt(DIM);
if(!Number.isInteger(DIM)||DIM<7||DIM>128)throw Error("dimension must be 7–128");
const B=15n*(N-1n)*(1n<<40n),Kt=DIM<=12?24:64;
const mn=(a,b)=>a<b?a:b,mx=(a,b)=>a>b?a:b;
const ceil=(a,b)=>(a+b-1n)/b;
const C=(n,k)=>{let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n+1-j)/BigInt(j);return r;};
const bn=Array.from({length:Kt+2},(_,j)=>C(2*j,j));

const refN=[1n],refD=[1n],wNum=[1n],wDen=[1n];
for(let j=1;j<=Kt+1;j++){
 const k=BigInt(j);
 refN.push((2n*k+N-3n)*refN[j-1]); refD.push(2n*k*refD[j-1]);
 wNum.push(2n*k*wNum[j-1]);wDen.push((2n*k+N-2n)*wDen[j-1]);
}
const an=bn.map((v,j)=>v*wNum[j]),ad=bn.map((v,j)=>4n**BigInt(j)*BigInt(j?2*j-1:1)*wDen[j]);
let rN=DIM%2?1n:14n,rD=DIM%2?2n:33n;
for(let k=DIM%2?3:4;k<DIM;k+=2){rN*=BigInt(k);rD*=BigInt(k+1);}
const tails=Q-rN*Q/rD-an.slice(1,Kt+1).reduce((a,b,i)=>a+Q*b*refN[i+1]/(ad[i+1]*refD[i+1]),0n);
function hlo(X,d){
 const L=d*d,A=X.map(x=>4n*(L-x*x));
 let pol=[1n];
 for(const a of A)pol=[...pol,0n].map((x,i)=>x-a*(pol[i-1]??0n));
 let coeff=[1n],power=1n,reduction=0n;
 for(let j=1;j<=Kt+1;j++){
  const k=BigInt(j);let raw=0n;
  for(let l=1;l<=Math.min(DIM-1,j);l++)raw-=(2n*k-BigInt(l))*pol[l]*coeff[j-l];
  if(raw<0n||raw%(2n*k))throw Error("generating recurrence");
  const u=raw/(2n*k);coeff.push(u);power*=4n*L;
  reduction+=j<=Kt?ceil(Q*u*an[j],power*ad[j]):ceil(tails*u*refD[j],power*refN[j]);
 }
 return Q-reduction;
}
function fit(X,d){
 const B=X.map(x=>Number(x)/Number(d));
 let A=[...B];
 for(let j=0;j<8;j++){
   const S=1+A.reduce((v,a)=>v+a*a,0);
   A=B.map((b,i)=>{
     if(!b)return 0;
     let a=A[i];
     for(let k=0;k<4;k++)a-=((S+2*a*a)*a-b*(S+2))/(S+6*a*a);
     return a;
   });
 }
 return A.map((a,i)=>B[i]===0?0n:BigInt(Math.max(1,Math.min(Number(R),Math.round(a*Number(R))))));
}
function sqrtFloor(n){
 if(n<=1n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}

const upSqrt=x=>{const a=sqrtFloor(x);return a*a===x?a:a+1n;};
// Exact lower bound for H1 at a rational endpoint m, with normalized tail moment T/B.
function lower(m,T){
 const k=ceil(B,T),rest=B-m;
 if(k<1n||k>N-1n)throw Error("tail range");
 const A=[m];
 if(k===1n){A.push(rest);}
 else {
  const p=(k*T-B)*B/(k-1n), rt=sqrtFloor(p);
  const bl=(B+rt)/k,bh=ceil(B+rt+1n,k);
  for(let i=1n;i<k;i++)A.push(rest*bl/B);
  A.push(rest*mx(0n,B-(k-1n)*bh)/B);
 }
 while(A.length<DIM)A.push(0n);
 A.sort((a,b)=>a>b?-1:a<b?1:0);
 const top=A.shift(),vec=A.map(x=>sqrtFloor(x*R*R/top));
 const h=mx(0n,hlo(vec,R)); return h*sqrtFloor(top*R*R/B)/R;
}
// Bounds on each candidate capped extremizer, preserving total mass in the dual.
const qt=q=>(N-1n)*q*q-2n*q*B+B*B;
const qtDen=(N-2n)*B;
function upperCandidates(ml,mh,ql,qh){
 const tl=qt(ql)/qtDen,th=ceil(qt(qh),qtDen);
 const A=[];
 for(let j=1n;j<N;j++){
  const r=N-j,lo=mx(0n,B-j*mh),hi=B-j*ml;
  if(hi<0n)break;
  const Wl=(B-mh)**2n*tl/B-(j-1n)*mh*mh;
  const Wh=ceil((B-ml)**2n*th,B)-(j-1n)*ml*ml;
  if(Wh*r<lo*lo||Wl>mh*hi)continue;
  const Dl=mx(0n,(r-1n)*(r*Wl-hi*hi)),Dh=mx(0n,(r-1n)*(r*Wh-lo*lo));
  const bl=j===1n?lo*ql/B:(lo+sqrtFloor(Dl))/r,bh=j===1n?ceil(hi*qh,B):ceil(hi+upSqrt(Dh),r);
  if(bl>mh)continue;
  A.push({j,r,bl,bh,lo,hi});
  if(bh<=ml)break;
 }
 // The all-caps uniform spectrum is covered analytically by stable rank six.
 return A;
}

function linearDual({j,r,bl,bh},ml,mh){
 // A midpoint is used ONLY to propose a probe; it need not be feasible.
 const mp=Number(ml+mh)/Number(2n*B), bp=Number(bl+bh)/Number(2n*B);
 const ap=r>1n?Math.max(0,(1-Number(j)*mp-bp)/Number(r-1n)):0;
 const probeBeta=[...Array(Number(j-1n)).fill(mp),bp,...Array(Number(r-1n)).fill(ap)];
 const probe=fit(probeBeta.map(x=>BigInt(Math.round(Number(R)*Math.sqrt(Math.min(1,x/mp))))),R);
 const P=[R,...probe],S=P.reduce((n,x)=>n+x*x,0n),D=S*S+2n*P.reduce((n,x)=>n+x**4n,0n);
 const Z=10n**11n; const wt=P.map(x=>ceil(Z*R*R,S+2n*x*x));
 const w0=wt.slice(0,Number(j)).reduce((a,b)=>a+b,0n),wb=wt[Number(j)];
 // When r=1 the remaining mass is all b; set the residual coefficient to zero.
 const wa=r>1n?wt[Number(j)+1]:0n;
 if(wt.slice(Number(j)+1).some(x=>x!==wa))throw Error('unmatched tail slopes');
 const mcoef=w0-j*wa,bcoef=wb-wa;
 const height=wa*B+mcoef*(mcoef<0n?ml:mh)+bcoef*(bcoef<0n?bl:bh);
 if(height<0n)throw Error("negative dual height");
 const num=(N+2n)*D*height*height*Q**4n,den=N**3n*R**4n*Z*Z*B*B;
 const base=sqrtFloor(sqrtFloor(num/den));
 return base**4n*den>=num?base:base+1n;
}

function certificate(start,end,depth){
 const cache=new Map();let maxd=0,leaves=0,pruned=0,fails=0,worst=Q,visit=0;
 const failExamples=[];
 function h(m,t){const k=m+":"+t;if(!cache.has(k))cache.set(k,lower(m,t));return cache.get(k);}
 function go(ml,mh,tl,th,d){
  visit++;
  // Necessary feasibility of a tail bounded by the maximum.
  if((qt(tl)/qtDen)*(B-mh)>mh*B){pruned++;return;}
  const tau = ceil(qt(th),qtDen);
  // At fixed m the capped maximum spectrum increases in majorization with q;
  // the dual decreases, so use the lower q edge. The packed minimum used
  // for H1 also increases in majorization, so use the upper q edge there.
  const U=upperCandidates(ml,mh,tl,tl);
  if(U.length===0){pruned++;return;}
  const H=mn(h(ml,tau),h(mh,tau));
  let V=0n;
  for(const a of U)V=mx(V,linearDual(a,ml,mh));
  if(H>=V){leaves++;maxd=Math.max(maxd,d);worst=mn(worst,H-V);return;}
  if(d>=depth){fails++;if(failExamples.length<20)failExamples.push([Number(ml)/Number(B),Number(tl)/Number(B),Number(H-V)/Number(Q)]);return;}
  const m=(ml+mh)/2n,t=(tl+th)/2n;
  go(ml,m,tl,t,d+1);go(ml,m,t,th,d+1);go(m,mh,tl,t,d+1);go(m,mh,t,th,d+1);
 }
 go(start,end,B/(N-1n),B,0);
 return {leaves,pruned,maxd,worst:String(worst),fails,visit,cache:cache.size,failExamples};
}
const chk=hlo(Array(DIM-1).fill(0n),R);
if(chk>rN*Q/rD||chk<rN*Q/rD-100n)throw Error("rank-one reference check");
// The remaining low-mass region follows from the analytic stable-rank bounds.
const cut = DIM>=120?3n:DIM>=16?4n:DIM>=9?5n:6n;
const result=certificate(B/cut,B,12);
if(result.fails)throw Error(JSON.stringify(result));
console.log(JSON.stringify({dim:DIM,...result}));
