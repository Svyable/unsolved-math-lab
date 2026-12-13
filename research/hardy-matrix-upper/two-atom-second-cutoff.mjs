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

const check=(x,m)=>{if(!x)throw Error(m)};
const [L0,U0,L1,U1]=bound(62n);
check(5n*(U0-L1)<8n*L1,"a(1/31)<8/5");
// 1 - 165/20000 exceeds (2-13/8)(1+13/8)=63/64.
check((20000n-165n)*64n>63n*20000n,"a < 13/8");
// At a<=13/8, F=0 implies s >= (3/13 -9/20000)/(21/8)^2.
check((3n*20000n-9n*13n)*64n*31n>13n*20000n*441n,"s > 1/31");
// Then a<=8/5, hence a[1+9/20000+(1+a)^2/28] < 2.
const d=20000n*25n*28n;
check(8n*(d+9n*25n*28n+169n*20000n)<10n*d,"contradict aP=2");
console.log({rectangles:Number(H*V),upperMoment:Number(U0-L1)/Number(L1)});
