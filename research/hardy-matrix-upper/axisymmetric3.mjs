// Exact arithmetic certificate; run with Node.js.

const sum=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n));
const neg=a=>a.map(v=>-v), sub=(a,b)=>sum(a,neg(b)), scale=(a,x)=>a.map(v=>v*x);
const mul=(a,b)=>{let R=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>R[i+j]+=x*y));return R;};
const pow=(a,n)=>{let r=[1n];for(let j=0;j<n;j++)r=mul(r,a);return r;};
function poly(m,l){
 const s=[1n,-1n], K=sum([m+2n],scale(pow(s,2),l)), N=mul(s,sum([m],scale(pow(s,2),l+2n)));
 const D=sum(pow(sum([m],scale(pow(s,2),l)),2),scale(sum([m],scale(pow(s,4),l)),2n));
 const P=sub(pow(sum(scale(mul(K,sum(scale(K,m),scale(N,l))),5n),pow(sub(K,N),2)),4),scale(mul(pow(K,4),pow(D,3)),9375n));
 return P;
}
const C=(n,k)=>{if(k<0||k>n)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n+1-i)/BigInt(i);return r;};
function bernSmall(P,q){
 const n=P.length-1; const fact=Array.from({length:n+1},(_,i)=>C(n,i)).reduce((a,b)=>a*b,1n);
 return P.map((_,k)=>P.slice(0,k+1).reduce((a,v,i)=>a+v*q**BigInt(n-i)*C(k,i)*(fact/C(n,i)),0n));
}
const zero=0n,Q=10n**9n, kN=64n;
function isqrt(n){
 if(n<=1n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}
function values(a,d,m,l){
 const K=(m+2n)*d*d+l*a*a;
 const N=a*(m*d*d+(l+2n)*a*a);
 const D=(m*d*d+l*a*a)**2n+2n*(m*d**4n+l*a**4n);
 return [N,K*d,D];
}
function hLower(n,k,l){
 const kk=k*k, nn=n*n, grid=kN*kN, den=kk*grid, QQ=Q*Q;
 let L=0n,p=0n;
 for(let a=0n;a<=kN;a++){
  const w=l===1n?a*a:grid-a*a;
  let v=isqrt(QQ*(kk*(grid-w)+nn*w)/den);
  if(a) L+=((3n*a-1n)*p+(3n*a-2n)*v)/(6n*a-3n);
  p=v;
 }
 return L;
}
function cover(m,l){
 const memo=new Map();let leaves=0,att=0,depth=0;
 function check(a,b,d,j){
  att++;
  const [n,k]=values(a,d,m,l), [_,kb,D]=values(b,d,m,l);
  const key=n+":"+k;
  let h=memo.get(key);if(h===undefined){h=hLower(n,k,l);memo.set(key,h);}
  if(27n*kb**4n*h**4n>=5n*D**3n*(Q*kN)**4n){leaves++;depth=Math.max(j,depth);return;}
  if(j>=22)throw Error("not certified: "+[a,b,d]);
  check(2n*a,a+b,2n*d,j+1);
  check(a+b,2n*b,2n*d,j+1);
 }
 check(0n,15n,16n,0);return {leaves,att,depth,evals:memo.size};
}
for (const m of [1n,2n]) {
 const l=3n-m, b=bernSmall(poly(m,l),16n);
 if (!(b[0]===0n&&b[1]===0n&&b.slice(2).every(x=>x>0n)))
  throw Error("failed near-scalar certificate, m="+m);
 const result=cover(m,l);
 const expected=m===1n?[1303,2605,15]:[584,1167,13];
 if([result.leaves,result.att,result.depth].some((v,i)=>v!==expected[i]))
  throw Error("changed replay counts");
 console.log("m="+m+", repeated singular values: "+JSON.stringify(result));
}
