// Exact dimension-three certificate. Run: node dimension3.mjs

const sums=(a,b)=>{let r=new Map(a);for(const [k,v] of b){const z=(r.get(k)||0n)+v;if(z)r.set(k,z);else r.delete(k);}return r;};
const sc=(a,v)=>new Map([...a].map(([k,x])=>[k,x*v]));
const sub=(a,b)=>sums(a,sc(b,-1n));
const times=(a,b)=>{let r=new Map;for(const [k,v] of a)for(const [l,w] of b){const z=(r.get(k+l)||0n)+v*w;if(z)r.set(k+l,z);else r.delete(k+l);}return r;};
const c=n=>new Map([[0,BigInt(n)]]);
const pow=(a,p)=>{let r=c(1);for(let i=0;i<p;i++)r=times(r,a);return r;};
const u=new Map([[100,1n]]),v=new Map([[1,1n]]);
const X=sub(c(1),u),Y=sub(X,v),X2=pow(X,2),Y2=pow(Y,2);
const S=sums(sums(c(1),X2),Y2),K=sums(S,c(2)),N=times(X,sums(S,sc(X2,2n))),M=times(Y,sums(S,sc(Y2,2n)));
const D=sums(pow(S,2),sc(sums(c(1),sums(pow(X2,2),pow(Y2,2))),2n));
const T=sums(sc(times(K,sums(K,sums(N,M))),10n),sums(pow(sub(K,N),2),sums(pow(sub(K,M),2),pow(sub(N,M),2))));
const P=sub(pow(T,4),sc(times(pow(K,4),pow(D,3)),150000n));
const deg=k=>Math.floor(k/100)+k%100;
const C=(n,k)=>{if(k>n||k<0)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n+1-i)/BigInt(i);return r;};
function bernTriangle(P,q){
 let d=Math.max(...[...P.keys()].map(deg));const fact=Array.from({length:d+1},(_,i)=>i+1).reduce((a,b)=>a*BigInt(b),1n);
 let res=[];
 for(let k=0;k<=d;k++)for(let l=0;k+l<=d;l++){
   let r=0n;
   for(const [id,p] of P){let i=Math.floor(id/100),j=id%100;
      if(i<=k&&j<=l)r+=p*q**BigInt(d-i-j)*C(k,i)*C(l,j)*(fact/(C(d,i)*C(d-i,j)));
   }
   res.push([k,l,r]);
 }return res;
}

const Q=10n**9n, R=10n**8n, Kt=64;
const ceil=(a,b)=>(a+b-1n)/b;
function hlo(x,y,d){
 const L=d*d, a=L-x*x,b=L-y*y;
 const base=4n*L;
 let u=1n,v=0n,power=1n, sum=0n;
 for(let j=1;j<=Kt+1;j++){
   const k=BigInt(j-1);
   const raw=(4n*k+2n)*(a+b)*u-16n*k*a*b*v;
   if(raw<0n||raw%(k+1n))throw Error('moment recurrence');
   const nu=raw/(k+1n);
   v=u; u=nu; power*=base;
   if(j<=Kt)sum+=ceil(Q*u,power*(4n*BigInt(j*j)-1n));
   else sum+=ceil(Q*u,power*BigInt(2*(2*Kt+1)));
 }
 return Q-sum;
}
function fit(x,y,d){
 const cubic=(v,S)=>{let lo=0n,hi=R+1n; const target=v*R*(S+2n*R*R);
  while(hi-lo>1n){let a=(lo+hi)/2n;if(d*a*(S+2n*a*a)<=target)lo=a;else hi=a;}
  return lo;
 };
 let a=x*R/d,b=y*R/d;
 for(let i=0;i<12;i++){let S=R*R+a*a+b*b;a=cubic(x,S);b=cubic(y,S);}
 return [a,b];
}
function sqrtFloor(n){
 if(n<=1n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}
function dhi(x,y,d){
 const [a,b]=fit(x,y,d);
 const S=R*R+a*a+b*b,k=S+2n*R*R;
 const D=S*S+2n*(R**4n+a**4n+b**4n);
 let n=1n,g=1n;
 for(const [v,aa] of [[x,a],[y,b]]) {
   if(!v)continue;
   const den=d*aa*(S+2n*aa*aa), num=v*R*k;
   if(den===0n)throw Error("bad candidate");
   if(num*g>den*n){n=num;g=den;}
 }
 const top=5n*D**3n*n**4n*Q**4n, bot=27n*k**4n*R**4n*g**4n;
 let v=sqrtFloor(sqrtFloor(top/bot));
 return v**4n*bot>=top?v:v+1n;
}
function globalCover(max=16){
 const M=2**max, saved=new Map();let visited=0, leaves=0, deep=0, local=0;
 const ex=[];
 function val(i,j){
   if(i<j)[i,j]=[j,i];
   let key=i*(M+1)+j,r=saved.get(key);
   if(r===undefined){r=hlo(BigInt(i),BigInt(j),BigInt(M))-dhi(BigInt(i),BigInt(j),BigInt(M));saved.set(key,r);}
   return r;
 }
 function run(i,j,h,k){
  if(i+h<=j)return;
  visited++;
  if(i>=15*M/16&&j>=15*M/16){local++;return;}
  let e=ceil(Q*BigInt(4+k),4n**BigInt(k+1));
  let vs=[val(i,j),val(i+h,j),val(i,j+h),val(i+h,j+h)];
  if(vs.every(v=>v>=e)){leaves++;deep=Math.max(deep,k);return;}
  if(k>=max){if(ex.length<10)ex.push([i,j,vs.map(String),String(e)]);return;}
  h/=2;
  for(const dx of [0,h])for(const dy of [0,h])run(i+dx,j+dy,h,k+1);
 }
 run(0,0,M,0); return {visited,leaves,deep,local,values:saved.size,ex};
}

const bc=bernTriangle(P,16n);
if(bc.length!==325||bc.some(([i,j,x])=>i+j<2 ? x!==0n : x<=0n))throw Error("scalar-corner positivity failed");
const report=globalCover();
if(report.ex.length||report.leaves!==3596||report.values!==3735||report.deep!==9||report.local!==1)throw Error(JSON.stringify(report));
console.log("Scalar corner: 325 exact Bernstein coefficients (322 strictly positive).");
console.log("Triangle exterior: "+JSON.stringify(report));
