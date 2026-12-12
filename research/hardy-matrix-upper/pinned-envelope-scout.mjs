// Floating scouts only; exact integer check of the unpinned obstruction.
if(51200000n*7n**4n<=500580n*22n**4n)throw Error('unpinned ratio check');
function I(G){
 let ans=0;const N=256;for(let i=0;i<N;i++){
  const th=(i+.5)*Math.PI/(2*N), t=Math.tan(th), y=t*t;
  const l=G.reduce((a,[b,k])=>a-.5*k*Math.log1p(y*b),0);
  const m=G.reduce((a,[b,k])=>a+k*b/(1+y*b),0);
  ans+=Math.exp(l)*m*(1+y);
 }return ans*Math.sqrt(Math.PI/2)/N;
}

function cut(n,m,s){
 const J=I([[1/n,n]]);
 const R=1-m,W=s-m*m;
 if(R<1e-12)return 3**(-.25)*(1+2/n)**.25*J/I([[1,1]]);
 let k=Math.min(n-1,Math.ceil(R*R/W-1e-9));
 let b=k<=1?R:(R+Math.sqrt((k*W-R*R)/(k-1)))/k,a=Math.max(0,R-(k-1)*b);
 const lo=I([[m,1],[b,Math.max(1,k-1)],[a,1]]);
 let r=n-1,S=R,Q=W,j=1;
 let bmax=0,vmax=0;
 for(;r>0;r--){
  if(r===1){bmax=S;break;}
  const beta=(S+Math.sqrt(Math.max(0,(r-1)*(r*Q-S*S))))/r;
  if(beta<=m+1e-12){bmax=beta;vmax=(S-beta)/(r-1);break;}
  j++;S-=m;Q-=m*m;
 }
 const G=[[m,j],[bmax,1],[vmax,r-1]].filter(([b,k])=>b>0&&k>0);
 let low=0,h=1;
 for(let q=0;q<55;q++){
  const w=(low+h)/2;
  const C=G.reduce((z,[b,k])=>{
   let l=0,r=1;for(let i=0;i<38;i++){const t=(l+r)/2,g=t*(1+2*t)**2;
    if(g>w*9*b)r=t;else l=t;}
   return z+k*(l+r)/2;
  },0);
  if(C>1)h=w;else low=w;
 }
 const M=(low+h)*4.5;
 let T=0,U=0;
 for(const [b,k] of G){
  let l=0,r=1;for(let i=0;i<50;i++){const t=(l+r)/2;if(t*(1+2*t)**2>M*b)r=t;else l=t;}
  const t=(l+r)/2;T+=k*t*t;U+=k*t**3;
 }
 const D=(1+2*T)/Math.sqrt(1+4*T+4*U)*((1+2/n)/(1+2*T))**.25;
 return D*J/lo;
}
console.log([7,10,16,32,120,9999].map(n=>{
 const rej=[];let total=0;for(let i=1;i<=60;i++){
  const m=1/n+(1-1/n)*i/60;
  const wmin=(1-m)**2/(n-1);
  const j=Math.floor((1-m)/m),wmax=j*m*m+(1-(j+1)*m)**2;
  for(let z=0;z<=20;z++){
   if(m>=1)continue;
   total++;const q=wmin+(wmax-wmin)*z/20,s=m*m+q,V=cut(n,m,s);
   if(V>1+1e-8)rej.push([m,s,V]);
  }
 }return {n,total,viol:rej.length,first:rej[0],last:rej.at(-1),max:Math.max(...rej.map(x=>x[2]),1)};
}));