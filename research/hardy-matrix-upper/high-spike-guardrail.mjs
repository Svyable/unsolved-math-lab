// Exact Gaussian high-spike comparison for Kovalev (6.6).
// Every acceptance uses directed BigInt arithmetic. No numeric quadrature.
const Q=1n<<48n, G=10000n, K=40;
const piL=333n, piD=106n; // Archimedean lower bound on pi
function ceil(a,b){return (a+b-1n)/b;}
function isqrt(n){if(n<2n)return n;let g=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let z=(g+n/g)>>1n;if(z>=g)return g;g=z;}}
function sqrtUp(a){const v=ceil(a*Q*Q,G*G),r=isqrt(v);return r*r===v?r:r+1n;}
const C=[1n];for(let k=1;k<=K+1;k++)C.push(C[k-1]*BigInt(4*k-2)/BigInt(k));
const pow4=k=>4n**BigInt(k);
const pow=(a,k)=>a**BigInt(k);
const coefUp=[0n],coefDown=[0n];
for(let k=1;k<=K;k++){
 const den=BigInt(2*k-1)*pow4(k);
 coefUp[k]=ceil(Q*C[k],den);coefDown[k]=Q*C[k]/den;
}
const tail=Q-coefDown.reduce((a,b)=>a+b,0n);
function momentUp(k,m){
 let v=0n;
 for(let j=0;j<=k;j++)v+=C[j]*C[k-j]*pow(m,j)*pow(G-m,k-j);
 return ceil(Q*v,pow4(k)*pow(G,k));
}
function angularRootDown(m){
 let s=0n;
 for(let k=1;k<=K;k++)s+=ceil(coefUp[k]*momentUp(k,m),Q);
 s+=ceil(tail*momentUp(K+1,m),Q);
 if(s>=Q)throw Error("unusable angular lower bound");
 return Q-s;
}
// F_33^4 upper bound, using E |G_3|=2 sqrt(2/pi) and the two-step recurrence.
let P=1n,D=1n;
for(let n=3n;n<33n;n+=2n){P*=n+1n;D*=n;}
const fNum=33n*35n*64n*P**4n*piD**2n, fDen=33n**4n*D**4n*piL**2n;
const sqrtTable=new Map();
const R=a=>{if(!sqrtTable.has(a))sqrtTable.set(a,sqrtUp(a));return sqrtTable.get(a);};

const Hs=new Map();
const H=m=>{if(!Hs.has(m))Hs.set(m,angularRootDown(m));return Hs.get(m);};
let coarse=0, fine=0, refined=0, fail=0;
function ok(m,x,step){
 const h=H(m+step),u=R((m+step)*(x+step))+R((G-m)*(G-x));
 const left=fNum*u**4n*G**2n*(2n*piD)**2n;
 const right=fDen*h**4n*(G**2n+2n*x*x)*piL**2n;
 return left<=right;
}
for(let m=7970n;m<G;m+=10n)for(let x=0n;x<G;x+=10n){
 coarse++;
 if(ok(m,x,10n))continue;
 refined++;
 for(let i=0n;i<10n;i++)for(let j=0n;j<10n;j++){
  fine++;
  if(!ok(m+i,x+j,1n)){fail++;if(fail<3)console.log([Number(m+i),Number(x+j)]);}
 }
}
console.log(JSON.stringify({coarse,refined,fine,fail,K}));
if(fail)throw Error("unverified boxes");
