// Unified directed certificate: all m >= 1/4, in every n >= 21.
// Floating point only proposes a probe; all comparisons and pruning use BigInt.
const Q=1n<<38n, R=10000n, B=3n*2n**18n;
const K64=64n, cap=65536n, U=20n, J=Number(64n*U);
const ceil=(a,b)=>(a+b-1n)/b;
function isqrt(n){if(n<2n)return n;let g=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let z=(g+n/g)>>1n;if(z>=g)return g;g=z;}}
function root(a){const n=a*Q,z=isqrt(n);return z*z===n?z:z+1n;}
function mul(a,b){return ceil(a*b,Q);}
function power(a,e){let u=Q;for(;e;e>>=1n,a=mul(a,a))if(e&1n)u=mul(u,a);return u;}
const piN=333n,piD=106n;
function factor(n){
 let P=1n,D=1n;
 for(let j=3n;j<n;j+=2n){P*=j+1n;D*=j;}
 return [n*(n+2n)*64n*P**4n*piD**2n,n**4n*D**4n*piN**2n];
}
// 1/sqrt(pi)> 564189/10^6 is certified below using pi<355/113.
const Inv=564189n,InvD=1000000n;
if(355n*Inv**2n>=113n*InvD**2n)throw Error("bad pi bound");
const cache=new Map();
function h(m,l){
 const key=m+"."+l;if(cache.has(key))return cache.get(key);
 let e=l, r=7;while(!(e&1n)&&r){e>>=1n;r--;}
 let sum=Q,tail;
 for(let j=1;j<=J;j++){
  const t=BigInt(j*j),den=B*2048n;
  const M=root(ceil(Q*den,den+t*m));
  let T=ceil(Q*den*l,den*l+t*(B-m)*64n);
  for(let i=0;i<r;i++)T=root(T);
  const v=Q-mul(M,power(T,e));
  if(v<0n)throw Error("bad probability");
  const f=v*4096n/t;
  sum+=(j===J?1n:2n)*f;
  if(j===J)tail=v/U;
 }
 // Trapezoids plus lower tail, minus (1/64)^2 * 4/8 = 1/8192.
 const H=(sum/128n+tail-ceil(Q,8192n))*Inv/InvD;
 cache.set(key,H);
 return H;
}
function probe(m,q){
 let beta=[m,(1-m)*q],dust=1-beta[0]-beta[1],lo=1,hi=9,w=[];
 for(let j=0;j<24;j++){let z=(lo+hi)/2;w=beta.map(b=>{let t=Math.min(z*b,1);for(let k=0;k<7;k++)t-=(t*(1+2*t)**2-z*b)/((1+2*t)*(1+6*t));return t;});if(w[0]+w[1]+z*dust>1)hi=z;else lo=z;}
 const a=BigInt(Math.max(0,Math.min(Number(R),Math.round(w[0]*Number(R))))), b=BigInt(Math.max(0,Math.min(Number(R-a),Math.round(w[1]*Number(R)))));
 return [a,b];
}
function ok(ml,mr,ql,qr,fNum,fDen,k){
 let l=qr?K64*B*B/(qr*qr):cap;if(l>cap)l=cap;
 const good=h(ml,l)<h(mr,l)?h(ml,l):h(mr,l);
 const [a,b]=probe(Number(ml+mr)/Number(2n*B), Number(ql)/Number(B));
 // cnum/cden is an upper bound on the maximum tail weight divided by L.
 let cnum=1n,cden=1n;
 if(k && ql){
  const disc=(k-1n)*(k*qr*qr-B*B);
  if(disc<0n)throw Error("infeasible box");
  const r=isqrt(disc), upper=r*r===disc?r:r+1n;
  if(B+upper<k*ql){cnum=B+upper;cden=k*ql;}
 }
 const da=R+2n*a, db=R*cden+2n*b*cnum, div=B*B*da*db;
 const val=m=> m*B*R*db+(B-m)*(B*db-2n*b*cden*ql)*da;
 const v=val(ml)>val(mr)?val(ml):val(mr);
 const left=fNum*(R*R+2n*(a*a+b*b))*v*v*Q**4n;
 const right=fDen*R*R*div*div*good**4n;
 return left*5001n**4n<right*5000n**4n;
}
function run(n,k){
 const factors=new Map();
 cache.clear();
 let done=0,split=0,depth=0,maxFail=0,pruned=0;
 const q=[[B/4n,B,0n,B,0]];
 while(q.length){
  const [ml,mr,ql,qr,d]=q.pop();
  // Tail max squares Q_tail <= m(1-m).
  if((k && k*qr*qr<B*B) || ql*ql*(B-mr)>mr*B*B){pruned++;continue;}
  // q <= qr/B implies n_actual >= 1 + ceil((B/qr)^2). Use an odd lower bound.
  let floor=qr ? 1n+ceil(B*B,qr*qr) : 65n;
  if(floor<n)floor=n;
  if(floor>65n)floor=65n;
  if(!(floor&1n))floor--;
  if(!factors.has(floor))factors.set(floor,factor(floor));
  const [fNum,fDen]=factors.get(floor);
  if(ok(ml,mr,ql,qr,fNum,fDen,k)){done++;depth=Math.max(depth,d);continue;}
  if(d>=24){maxFail++;if(maxFail===1)console.log(JSON.stringify([ml,mr,ql,qr].map(v=>Number(v)/Number(B))));if(maxFail>=50)break;continue;}
  split++;
  if(mr-ml>=qr-ql){let c=(ml+mr)>>1n;q.push([c,mr,ql,qr,d+1],[ml,c,ql,qr,d+1]);}
  else {let c=(ql+qr)>>1n;q.push([ml,mr,c,qr,d+1],[ml,mr,ql,c,d+1]);}
 }
 console.log(JSON.stringify({dimensionFloor:Number(n),dimensionCeiling:k?Number(k+1n):null,done,split,depth,pruned,maxFail,cache:cache.size}));
 if(maxFail||q.length)throw Error("unresolved certificate boxes");
 
}
run(27n,0n); // No upper dimension cutoff.
run(21n,25n); // At most 25 tail coordinates (21 <= n <= 26).
