// Exact dimension-four Hardy certificate. Run: node dimension4.mjs
const sums=(a,b)=>{let r=new Map(a);for(const [k,v] of b){const z=(r.get(k)||0n)+v;if(z)r.set(k,z);else r.delete(k);}return r;};
const sc=(a,v)=>new Map([...a].map(([k,x])=>[k,x*v]));
const sub=(a,b)=>sums(a,sc(b,-1n));
const times=(a,b)=>{let r=new Map;for(const [k,v] of a)for(const [l,w] of b){const z=(r.get(k+l)||0n)+v*w;if(z)r.set(k+l,z);else r.delete(k+l);}return r;};
const c=n=>new Map([[0,BigInt(n)]]);
const pow=(a,p)=>{let r=c(1);for(let i=0;i<p;i++)r=times(r,a);return r;};

const dd=(k)=>[Math.floor(k/10000),Math.floor(k/100)%100,k%100];
const dg=k=>dd(k).reduce((s,x)=>s+x,0);
const C=(n,k)=>{if(k>n||k<0)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n+1-i)/BigInt(i);return r;};
function polynomial(){
 let A=[c(1)];
 for(const k of [10000,100,1])A.push(sub(A.at(-1),new Map([[k,1n]])));
 const A2=A.map(x=>pow(x,2)), S=A2.reduce(sums), K=sums(S,c(2));
 const N=A.map((x,i)=>times(x,sums(S,sc(A2[i],2n))));
 const D=sums(pow(S,2),sc(A2.map(x=>pow(x,2)).reduce(sums),2n));
 const T=sums(sc(times(K,N.reduce(sums)),12n),N.flatMap((v,i)=>N.slice(i+1).map(w=>pow(sub(v,w),2))).reduce(sums));
 return sub(pow(T,4),sc(times(pow(K,4),pow(D,3)),497664n));
}
function bern(q){
 const P=polynomial(), d=Math.max(...[...P.keys()].map(dg));
 const B=Array.from({length:d+1},(_,i)=>Array.from({length:d+1},(_,j)=>C(i,j)));
 const fact=Array.from({length:d+1},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n);
 const prep=[...P].map(([id,p])=>{
  const [i,j,k]=dd(id),u=i+j+k;
  return [i,j,k,p*BigInt(q)**BigInt(d-u)*(fact/(B[d][i]*B[d-i][j]*B[d-i-j][k]))];
 });
 let negative=0,zero=0,positive=0;
 for(let x=0;x<=d;x++)for(let y=0;x+y<=d;y++)for(let z=0;x+y+z<=d;z++){
  let v=0n;
  for(const [i,j,k,a] of prep)if(i<=x&&j<=y&&k<=z)v+=a*B[x][i]*B[y][j]*B[z][k];
  if(v<0n)negative++;else if(!v)zero++;else positive++;
 }
 return {d,negative,zero,positive};
}
const Q=10n**9n,R=10n**8n, Kt=24;
const ceil=(a,b)=>(a+b-1n)/b;
const bn=Array.from({length:Kt+2},(_,j)=>C(2*j,j));
const bd=bn.map((_,j)=>j?4n**BigInt(j)*BigInt(2*j-1)*BigInt(j+1):1n);
const tails=Q-14n*Q/33n-bn.slice(1,Kt+1).reduce((s,f,i)=>{
 let j=i+1;return s+Q*f*f*BigInt(2*j+1)/(bd[j]*4n**BigInt(j));
},0n);
function hlo(X,d){
 const L=d*d,A=X.map(x=>4n*(L-x*x)), [a,b,c]=A;
 const pol=[1n,-a-b-c,a*b+a*c+b*c,-a*b*c];
 let coeff=[1n],power=1n,reduction=0n;
 for(let j=1;j<=Kt+1;j++){
  let k=BigInt(j),raw=0n;
  for(let l=1;l<=Math.min(3,j);l++)raw-=(2n*k-BigInt(l))*pol[l]*coeff[j-l];
  if(raw<0n||raw%(2n*k))throw Error("generating recurrence");
  let u=raw/(2n*k);coeff.push(u);power*=4n*L;
  if(j<=Kt)reduction+=ceil(Q*u*bn[j],power*bd[j]);
  else reduction+=ceil(tails*u*4n**k,power*BigInt(2*j+1)*bn[j]);
 }
 return Q-reduction;
}
function fit(X,d){
 const cubic=(v,S)=>{let lo=0n,hi=R+1n;const target=v*R*(S+2n*R*R);
  while(hi-lo>1n){let a=(lo+hi)/2n;if(d*a*(S+2n*a*a)<=target)lo=a;else hi=a;}
  return lo;
 };
 let A=X.map(x=>x*R/d);
 for(let i=0;i<7;i++){const S=R*R+A.reduce((s,x)=>s+x*x,0n);A=X.map(x=>cubic(x,S));}
 return A;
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
 const top=3n*D**3n*n**4n*Q**4n,bot=32n*K**4n*R**4n*g**4n;
 const v=sqrtFloor(sqrtFloor(top/bot));return v**4n*bot>=top?v:v+1n;
}
function cover(max=13){
 const M=2**max, saved=new Map();let visited=0,leaves=0,depth=0,local=0,fail=0;
 const ex=[];
 function val(X){
   const sym=[...X].sort((x,y)=>y-x),key=sym.join(",");
   if(!saved.has(key)){
     const v=sym.map(BigInt), d=BigInt(M);
     saved.set(key,hlo(v,d)-dhi(v,d));
   }
   return saved.get(key);
 }
 function go(i,j,l,h,k){
   if(i+h<=j||j+h<=l)return;
   visited++;
   if(12*l>=11*M&&12*j>=11*M&&12*i>=11*M){local++;return;}
   let e=ceil(Q*BigInt(4+k),2n*4n**BigInt(k));
   const mn=Math.min(i,j,l);
   if(mn){const f=ceil(3n*Q*BigInt(M),32n*BigInt(mn)*4n**BigInt(k));if(f<e)e=f;}
   let ok=true;
   for(let x of [i,i+h])for(let y of [j,j+h])for(let z of [l,l+h])if(ok&&val([x,y,z])<e)ok=false;
   if(ok){leaves++;depth=Math.max(depth,k);return;}
   if(k>=max){fail++;if(ex.length<10)ex.push([i,j,l,e.toString(),val([i,j,l]).toString()]);return;}
   h/=2;
   for(const x of [i,i+h])for(const y of [j,j+h])for(const z of [l,l+h])go(x,y,z,h,k+1);
 }
 go(0,0,0,M,0);return {visited,leaves,depth,local,values:saved.size,fail,ex};
}
const local=bern(12);
if(local.d!==24||local.negative!==0||local.zero!==4||local.positive!==2921)throw Error("scalar corner certificate");
const full=cover(9);
if(full.fail||full.leaves!==4183||full.values!==5389||full.depth!==6||full.local!==16)throw Error(JSON.stringify(full));
console.log("Scalar simplex: "+JSON.stringify(local));
console.log("Ordered cube exterior: "+JSON.stringify(full));
