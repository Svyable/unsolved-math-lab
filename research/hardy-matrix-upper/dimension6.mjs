// Exact dimension-six Hardy certificate. Run: node dimension6.mjs
const sums=(a,b)=>{let r=new Map(a);for(const [k,v] of b){const z=(r.get(k)||0n)+v;if(z)r.set(k,z);else r.delete(k);}return r;};
const sc=(a,v)=>new Map([...a].map(([k,x])=>[k,x*v]));
const sub=(a,b)=>sums(a,sc(b,-1n));
const times=(a,b)=>{let r=new Map;for(const [k,v] of a)for(const [l,w] of b){const z=(r.get(k+l)||0n)+v*w;if(z)r.set(k+l,z);else r.delete(k+l);}return r;};
const c=n=>new Map([[0,BigInt(n)]]);
const pow=(a,p)=>{let r=c(1);for(let i=0;i<p;i++)r=times(r,a);return r;};

const C=(n,k)=>{if(k>n||k<0)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n+1-i)/BigInt(i);return r;};
const DIM=6;
const place=Array.from({length:DIM-1},(_,i)=>100**(DIM-2-i));
const dd=k=>place.map(v=>Math.floor(k/v)%100), dg=k=>dd(k).reduce((a,b)=>a+b,0);
const elements=(n,k,p=[])=>!k?[p]:Array.from({length:n+1},(_,i)=>elements(n-i,k-1,[...p,i])).flat();
function polynomial(){
 let A=[c(1)];
 for(const k of place)A.push(sub(A.at(-1),new Map([[k,1n]])));
 const A2=A.map(x=>pow(x,2)), S=A2.reduce(sums), K=sums(S,c(2));
 const N=A.map((x,i)=>times(x,sums(S,sc(A2[i],2n))));
 const D=sums(pow(S,2),sc(A2.map(x=>pow(x,2)).reduce(sums),2n));
 const T=sums(sc(times(K,N.reduce(sums)),2n*BigInt(DIM+2)),N.flatMap((v,i)=>N.slice(i+1).map(w=>pow(sub(v,w),2))).reduce(sums));
 return sub(pow(T,4),sc(times(pow(K,4),pow(D,3)),16n*BigInt(DIM)*BigInt(DIM+2)**5n));
}
function bern(q){
 const P=polynomial(), d=[...P.keys()].reduce((a,k)=>Math.max(a,dg(k)),0);
 const B=Array.from({length:d+1},(_,i)=>Array.from({length:d+1},(_,j)=>C(i,j)));
 const fact=Array.from({length:d+1},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n);
 let m=new Map();
 for(const [id,p] of P){
  const idx=dd(id);let s=d,den=1n;for(const i of idx){den*=B[s][i];s-=i;}
  m.set(id,p*BigInt(q)**BigInt(s)*(fact/den));
 }
 const E=elements(d,DIM-1).map(x=>[x.reduce((a,v,i)=>a+v*place[i],0),x]);
 for(let i=0;i<DIM-1;i++){
  const r=new Map;
  for(const [id,e] of E){
   let w=0n;for(let j=0;j<=e[i];j++){const x=m.get(id-(e[i]-j)*place[i]);if(x)w+=x*B[e[i]][j];}
   if(w)r.set(id,w);
  }m=r;
 }
 const w=[...m.values()], neg=w.filter(v=>v<0n).length;
 return {d,negative:neg,zero:E.length-m.size,positive:m.size-neg};
}
const Q=10n**9n,R=10n**8n,Kt=36,CORNER=10;
const ceil=(a,b)=>(a+b-1n)/b;
const bn=Array.from({length:Kt+2},(_,j)=>C(2*j,j));
const bd=bn.map((_,j)=>j?4n**BigInt(j)*BigInt(2*j-1)*BigInt(j+1)*BigInt(j+2):1n);
const refNum=(j)=>bn[j]*BigInt(2*j+1)*BigInt(2*j+3);
const refDen=j=>3n*4n**BigInt(j);
const tails=Q-56n*Q/165n-bn.slice(1,Kt+1).reduce((a,b,i)=>{
 const j=i+1;
 return a+2n*Q*b*refNum(j)/(bd[j]*refDen(j));
},0n);
function hlo(X,d){
 const L=d*d,A=X.map(x=>4n*(L-x*x));
 let pol=[1n];
 for(const a of A)pol=[...pol,0n].map((x,i)=>x-a*(pol[i-1]??0n));
 let coeff=[1n],power=1n,reduction=0n;
 for(let j=1;j<=Kt+1;j++){
  let k=BigInt(j),raw=0n;
  for(let l=1;l<=Math.min(5,j);l++)raw-=(2n*k-BigInt(l))*pol[l]*coeff[j-l];
  if(raw<0n||raw%(2n*k))throw Error("generating recurrence");
  let u=raw/(2n*k);coeff.push(u);power*=4n*L;
  if(j<=Kt)reduction+=ceil(2n*Q*u*bn[j],power*bd[j]);
  else reduction+=ceil(tails*u*refDen(j),power*refNum(j));
 }
 return Q-reduction;
}
// Floating point only chooses a probe; every dominance bound for that probe is exact.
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

function dhi(X,d){
 const A=fit(X,d),S=R*R+A.reduce((s,x)=>s+x*x,0n),K=S+2n*R*R;
 const D=S*S+2n*(R**4n+A.reduce((s,x)=>s+x**4n,0n));let n=1n,g=1n;
 for(let i=0;i<X.length;i++){
   const x=X[i],a=A[i];if(!x)continue;
   const den=d*a*(S+2n*a*a),num=x*R*K;
   if(den===0n)throw Error("bad probe");
   if(num*g>den*n){n=num;g=den;}
 }
 const top=8n*D**3n*n**4n*Q**4n,bot=216n*K**4n*R**4n*g**4n;
 const v=sqrtFloor(sqrtFloor(top/bot));return v**4n*bot>=top?v:v+1n;
}

const box=Array.from({length:32},(_,i)=>Array.from({length:5},(_,j)=>(i>>j)&1));
function gcd2(X,M){while((M&1)===0&&X.every(x=>!(x&1))){X=X.map(x=>x/2);M/=2;}return [X,M];}
function cover(max=9){
 const M=2**max,saved=new Map();let visited=0,leaves=0,depth=0,local=0,fail=0;
 const ex=[];
 function val(X){
   const sym=[...X].sort((x,y)=>y-x),key=sym.reduce((a,x)=>a*(M+1)+x,0);
   if(!saved.has(key)){
     const [r,m]=gcd2(sym,M), v=r.map(BigInt),d=BigInt(m);
     saved.set(key,hlo(v,d)-dhi(v,d));
   }
   return saved.get(key);
 }
 function go(i,h,k){
   if(i.some((v,j)=>j<4&&v+h<=i[j+1]))return;
   visited++;
   const mn=Math.min(...i);
   if(CORNER*mn>=(CORNER-1)*M){local++;return;}
   let e=ceil(Q*BigInt(5+k),4n**BigInt(k));
   if(mn){const f=ceil(5n*Q*BigInt(M),48n*BigInt(mn)*4n**BigInt(k));if(f<e)e=f;}
   let ok=box.every(d=>val(d.map((s,j)=>i[j]+s*h))>=e);
   if(ok){leaves++;depth=Math.max(depth,k);return;}
   if(k>=max){fail++;if(ex.length<10)ex.push([i,e.toString(),val(i).toString()]);return;}
   h/=2;for(const d of box)go(d.map((s,j)=>i[j]+s*h),h,k+1);
 }
 go([0,0,0,0,0],M,0);return {visited,leaves,depth,local,values:saved.size,fail,ex};
}

const local=bern(CORNER);
if(local.d!==24||local.negative!==0||local.zero!==6||local.positive!==118749)
  throw Error(JSON.stringify(local));
const full=cover(8);
if(full.fail||full.leaves!==1618266||full.values!==2440968||full.depth!==6||full.local!==16)
  throw Error(JSON.stringify(full));
console.log("Scalar simplex: "+JSON.stringify(local));
console.log("Ordered cube exterior: "+JSON.stringify(full));
