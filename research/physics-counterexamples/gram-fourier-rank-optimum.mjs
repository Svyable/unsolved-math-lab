// Exact rational arithmetic for the block minimizer and its coefficient.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const F=(a,b=1n)=>{if(b===0n)throw Error('zero denom');if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
const A=([a,b],[c,d])=>F(a*d+b*c,b*d), M=([a,b],[c,d])=>F(a*c,b*d), D=([a,b],[c,d])=>F(a*d,b*c), N=([a,b])=>[-a,b], Q=(x,y)=>A(x,N(y));
const E=([a,b],[c,d])=>a===c&&b===d,S=(x)=>M(x,x),Z=F(0n),U=F(1n);
const make=(d,fn)=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>fn(i,j)));
const mat=(x,y)=>make(x.length,(i,j)=>x[i].reduce((v,z,k)=>A(v,M(z,y[k][j])),Z));
const scale=(x,k)=>x.map(r=>r.map(v=>M(k,v)));
const plus=(x,y)=>make(x.length,(i,j)=>A(x[i][j],y[i][j]));
const tr=(x)=>x.reduce((z,row,i)=>A(z,row[i]),Z);
const transpose=(x)=>make(x.length,(i,j)=>x[j][i]);
const same=(x,y)=>x.every((r,i)=>r.every((v,j)=>E(v,y[i][j])));
const f2=(x)=>x.reduce((r,row)=>row.reduce((s,v)=>A(s,S(v)),r),Z);
let checks=0;
for(let d=2;d<=9;d++){
 const b=BigInt(d), c=F(1n,3n), gp=F(b+2n,3n), gm=F(2n,3n), sum=A(gp,gm);
 const T=make(d,()=>F(1n,b)), I=make(d,(i,j)=>i===j?U:Z), P=plus(I,scale(T,F(-1n)));
 const Ginv=plus(scale(T,D(U,gp)),scale(P,D(U,gm)));
 for(let s=0;s<80;s++){
  const raw0=make(d,(i,j)=>F(BigInt((i*i+j*j+i*j+2*s*(i+j)+s*s*(i+j)**3)%19-9)));
  const raw1=make(d,(i,j)=>F(BigInt((i-j)*(i+j+s)**2%13)));
  const X=mat(mat(P,raw0),P), Y=mat(mat(P,raw1),P), B=make(d,(i,j)=>M(c,Q(M(F(1n,2n),A(X[i][i],X[j][j])),X[i][j])));
  const R=plus(plus(scale(plus(mat(mat(T,B),T),mat(mat(P,B),P)),F(1n,2n)),scale(mat(mat(T,B),P),D(gp,sum))),scale(mat(mat(P,B),T),D(gm,sum)));
  const Ri=scale(Y,M(c,F(-1n,2n)));
  if(!same(plus(R,transpose(R)),B)||!same(plus(Ri,scale(transpose(Ri),F(-1n))),scale(Y,N(c))))throw Error('residual');
  for(let i=0;i<d;i++)if(!E(R[i][i],Z)||!E(Ri[i][i],Z))throw Error('diagonal');
  const drift=D(A(tr(mat(mat(transpose(R),Ginv),R)),tr(mat(mat(transpose(Ri),Ginv),Ri))),F(b));
  const t=tr(X),ds=X.reduce((z,row,i)=>A(z,S(Q(row[i],D(t,F(b))))),Z);
  const exact=M(S(c),A(A(D(S(t),M(F(4n*b),gp)),D(A(f2(X),f2(Y)),M(F(4n*b),gm))),D(ds,M(F(4n),sum))));
  if(!E(drift,exact))throw Error('cost');
  checks++;
 }
}
// Fourier identities in the group ring of Z/d, specialized by the
// augmentation relation 1+z+...+z^(d-1)=0 for a primitive dth root.
let fourier=0;
for(let d=2;d<=64;d++)for(let k=0;k<d;k++)for(let l=0;l<d;l++){
 const counts=new Array(d).fill(0);
 for(let j=0;j<d;j++) counts[((k-l)*j%d+d)%d]++;
 if(k===l?counts[0]!==d:counts[0]===d)throw Error('mode');
 // For k-l != 0, its orbit is a proper-root full period; after grouping by
 // gcd this is the all-ones relation on the order of z^(k-l).
 const support=counts.filter(x=>x>0);
 if(support.length*support[0]!==d||!support.every(x=>x===support[0])||(k!==l&&support.length===1))throw Error('orthogonality');
 fourier++;
}
const ratio=D(A(F(1n,2n),U),A(F(1n,2n),F(2n)));
if(!E(ratio,F(3n,5n)))throw Error('qutrit');
console.log({blockCostChecks:checks,fourierModeChecks:fourier,exactQutritSquaredRatio:'3/5'});
