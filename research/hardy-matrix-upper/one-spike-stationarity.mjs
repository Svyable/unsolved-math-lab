const S=10n**16n, H=512n, V=32n, E=65536n;
const ceil=(a,b)=>(a+b-1n)/b;
function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function expBounds(n,d){
  let l=S*(E*d-n)/(E*d), h=ceil(S*E*d,E*d+n);
  for(let i=0;i<16;i++){l=l*l/S;h=ceil(h*h,S)}
  return [l,h];
}
function at(j,q){const d=H*H+j*j;
 const [eL,eU]=expBounds(j*j,q*H*H);
 const t=isqrt(S*S*H*H/d);
 const l=eL*t/S, u=ceil(eU*(t+1n),S);
 return [l,u,l*H*H/d,ceil(u*H*H,d)];
}
function bound(q){
 let lo0=0n,hi0=0n,lo1=0n,hi1=0n;
 for(let j=0n;j<=H*V;j++){
   const [l,u,a,b]=at(j,q);
   if(j>0n){lo0+=l;lo1+=a}
   if(j<H*V){hi0+=u;hi1+=b}
 }
 const tail=ceil(expBounds(V*V,q)[1]*q*H,2n*V);
 return [lo0,hi0+tail,lo1,hi1+tail]; // common denominator S*H
}
const aAt100=bound(100n), aAt80=bound(80n);
function ratio(b){return [Number(b[0]-b[3])/Number(b[3]),Number(b[1]-b[2])/Number(b[2])]}
function cmpTo2(n,d,q){ // sign of a[1+ (2/q)(1+a)^2] -2
 return q*n*d*d+2n*n*(d+n)**2n-2n*q*d**3n;
}
const [L1,U1,L2,U2]=aAt100;
if(cmpTo2(L1-U2,U2,100n)<=0n)throw Error('left sign');
const [l1,u1,l2,u2]=aAt80;
if(cmpTo2(u1-l2,l2,80n)>=0n)throw Error('right sign');
if(3n*(l1-u2)<=5n*u2)throw Error('a > 5/3');
console.log({leftA:ratio(aAt100),rightA:ratio(aAt80),rectangles:2*Number(H*V)});
// P(1+t)=2-6t-8t^2-4t^3-2t^4, and
// the seed-sign polynomial D(a)=1+3a+2a^2-a^3-a^4
// has all negative coefficients at a=5/3+t after multiplying by 81.
