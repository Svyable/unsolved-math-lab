// Exact rational controls for the QN-28 proof.
const gcd=(a,b)=>{a=a<0n?-a:a; b=b<0n?-b:b; while(b)[a,b]=[b,a%b];return a;};
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return b<0n?[-a/g,-b/g]:[a/g,b/g];};
const A=([a,b],[c,d])=>q(a*d+b*c,b*d), N=([a,b])=>[-a,b], S=(a,b)=>A(a,N(b)), M=([a,b],[c,d])=>q(a*c,b*d), D=([a,b],[c,d])=>q(a*d,b*c), E=([a,b],[c,d])=>a===c&&b===d, sq=x=>M(x,x);
const I=q(1), zero=q(0), two=q(2), four=q(4), chk=(b,m)=>{if(!b)throw Error(m);};
const gt=(a,b=zero)=>S(a,b)[0]>0n;
const dot=(p,r)=>A(M(p[0],r[0]),M(p[1],r[1]));
let cases=0,factors=0;
for(let n=3;n<=24;n++)for(let m=1;m<n;m++){
 const h=q(m,n), a=D(S(I,sq(h)),A(I,sq(h))), b=D(M(two,h),A(I,sq(h))), c=S(sq(a),sq(b));if(!gt(c))continue;
 const s=M(two,M(a,b)), p=M(c,s), u=A(I,sq(c)), v=M(two,c), k=A(u,v);
 chk(E(A(sq(a),sq(b)),I)&&E(A(sq(c),sq(s)),I),"probe normalization");
 for(const sign of [q(1),q(-1)]){
  const bs=M(sign,b), x=[a,bs], y=[N(bs),a], L=[M(A(I,c),bs),M(S(I,c),a)];
  chk(E(dot(y,L),zero)&&E(dot(x,y),zero),"jump-line kernel");
  const drift=[N(D(M(sq(S(I,c)),a),two)),N(D(M(k,bs),two))];
  chk(E(dot(y,drift),N(M(sign,p))),"drift signs");
  chk(E(dot(y,[N(bs),a]),I),"Hamiltonian y amplitude");
  chk(E(dot(y,[bs,a]),c)&&E(dot(y,[a,N(bs)]),N(M(sign,s))),"real Pauli amplitudes");
 }
 const gate=A(S(M(sq(c),c),I),A(M(two,sq(c)),M(four,c)));
 const margin=S(M(k,A(k,u)),M(four,S(I,sq(c))));
 chk(E(margin,M(M(two,A(I,c)),gate)),"overlap polynomial");
 for(let j=1;j<19;j++){
  const z=q(j,19), P=A(M(u,sq(z)),M(v,z));
  const v1=D(S(sq(k),sq(P)),M(sq(z),S(I,sq(z))));
  const v2=M(A(u,D(v,A(I,z))),A(A(u,D(v,z)),D(k,sq(z))));
  chk(E(v1,v2)&&gt(v1,M(k,A(k,u))),"factored quotient");factors++;
 }
 for(let i=1;i<8;i++){const w=q(i,8), hy=M(S(M(two,w),I),p);
  chk(E(A(M(w,sq(S(hy,p))),M(S(I,w),sq(A(hy,p)))),M(four,M(M(w,S(I,w)),sq(p)))),"unequal weight loss");
 }
 cases++;
}
const cs=q(1,2);
chk(E(D(M(four,sq(sq(A(I,cs)))),M(sq(cs),S(I,sq(cs)))),q(108)),"optimum squared");
const mulS2=([x,y],[a,b])=>[x*a+2n*y*b,x*b+y*a];
chk(String(mulS2([6n,4n],[6n,4n]))==="68,48","canonical squared");
console.log({cases,factors,canonicalSquared:[68,48],designSquared:108});
