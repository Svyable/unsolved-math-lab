// Directed rational rectangle certificate for a one-spike Hardy witness.
const Q=10n**24n, M=65536n, N=8n*M, K=M*M;
function isqrt(x){if(!x)return 0n;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const b=(a+x/a)>>1n;if(b>=a)return a;a=b}}
let w=Q, ratio=Q-Q/(2n*K)-1n;
const ratioStep=Q-Q/K-1n;
let oldA=0n,sumA=0n,sumB=0n;
for(let i=1n;i<=N;i++){
 w=w*ratio/Q;ratio=ratio*ratioStep/Q;
 const den=isqrt((40n*i*i+K)*Q*Q/(40n*K))+1n;
 const a=w*i*i*Q/(K*den), b=w*Q/den;
 sumA+=a<oldA?a:oldA;sumB+=b;
 oldA=a;
}
const require=(good,msg)=>{if(!good)throw Error(msg)};
require(sumA*797884n>776740n*Q*M,"A lower");
require(sumB*797884n>2083910n*Q*M,"B lower");
// Gaussian prefactor > 797884/10^6 from pi <355/113.
require(797884n**2n*355n<226n*10n**12n,"density factor");
// Compare (a^2+s*b^2)^2+2*a^4 versus rational edge upper.
const a=77674n,b=208391n,d=100000n;
const lowerN=(40n*a*a+b*b)**2n+2n*40n**2n*a**4n,lowerD=40n**2n*d**4n;
const dq=207500n,dn=144n; // 144/(25*8300)
const piN=355n,piD=113n;
const upperD=8n*piD*piD*7n*dq*dq;
const upperN=piN*piN*7n*dq*dq+11n*dn*8n*piD*piD*dq+dn*dn*8n*piD*piD*7n;
require(lowerN*upperD>upperN*lowerD,"strict objective gap");
console.log({cells:Number(N),aLower:Number(sumA*797884n/(M*Q))/1e6,bLower:Number(sumB*797884n/(M*Q))/1e6});
