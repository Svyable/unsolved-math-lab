// Exact rational replay of the near-coincident Rayleigh envelope.
const Q=(n,d=1n)=>[BigInt(n),BigInt(d)];
const add=([a,b],[c,d])=>[a*d+c*b,b*d], neg=([a,b])=>[-a,b];
const sub=(x,y)=>add(x,neg(y)), mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c], sq=x=>mul(x,x);
const le=([a,b],[c,d])=>a*d<=c*b;
const one=Q(1),check=(v,m)=>{if(!v)throw Error(m)};
let cases=0, controls=0;
for(let n=2n;n<=70n;n++)for(let m=1n;m<n;m++){
 const d=n*n+m*m,c=Q(n*n-m*m,d),e=Q(2n*n*m,d),q=sq(e);
 if(!le(Q(9,10),c))continue;
 const u=add(one,sq(c)),k=sq(add(one,c));
 check(le(Q(18),div(mul(k,add(k,u)),sq(c))),"dissipative margin");
 check(le(mul(Q(4),add(q,sq(add(one,div(e,c))))),Q(10)),"coherent curvature");
 for(let s=1n;s<=35n;s++)for(let t=0n;t<s;t++){
  const d2=s*s+t*t,z=Q(s*s-t*t,d2),sv=Q(2n*s*t,d2),r=mul(z,sv);
  const P=add(mul(u,sq(z)),mul(Q(2),mul(c,z)));
  const raw=add(sq(div(P,c)),add(mul(Q(4),mul(div(P,c),mul(e,r))),
   mul(Q(4),mul(sq(r),add(q,sq(add(one,div(e,c))))))));
  const bound=add(sq(div(k,c)),mul(Q(81,8),q));
  check(le(raw,bound),"uniform high-overlap envelope");
  cases++;if(t===0n)controls++;
 }
}
console.log({cases,controls});
