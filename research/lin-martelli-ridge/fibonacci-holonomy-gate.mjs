// Ring Z[phi], phi^2=phi+1. Facet coordinates stored doubled.
const I=(a,b=0n)=>[a,b], add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b];
const mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d], eq=([a,b],[c,d])=>a===c&&b===d;
const O=I(0n), E=I(1n), F=I(0n,1n), F2=I(1n,1n);
const basis=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>i===j?E:O));
const perm=(a)=>a.length===0?[[]]:a.flatMap((v,i)=>perm(a.filter((_,k)=>k!==i)).map(b=>[v,...b]));
const even=p=>p.reduce((s,x,i)=>s+p.slice(i+1).filter(y=>y<x).length,0)%2===0;
const vs=[];
for(let i=0;i<4;i++) for(const sign of [-2n,2n])vs.push(Array.from({length:4},(_,j)=>I(i===j?sign:0n)));
for(let s=0;s<16;s++)vs.push(Array.from({length:4},(_,j)=>I(s&(1<<j)?1n:-1n)));
for(const p of perm([0,1,2,3]).filter(even))for(let s=0;s<8;s++){
 const t=[F,I(-1n,1n),E,O].map((v,i)=>s&(1<<i)?neg(v):v);vs.push(p.map(i=>t[i]));
}
const dot=(x,y)=>x.reduce((a,z,i)=>add(a,mul(z,y[i])),O);
const diag=[neg(F),I(2n),I(2n),I(2n),I(2n)]; // form 2B_original
const form=(x,y)=>x.reduce((a,z,i)=>add(a,mul(diag[i],mul(z,y[i]))),O);
if(vs.length!==120||new Set(vs.map(String)).size!==120)throw Error('facets');
let adjacent=0, forms=0;
for(let i=0;i<120;i++){
 const v=vs[i], V=[I(2n),...v]; // twice the normal
 if(!eq(dot(v,v),I(4n)))throw Error('unit normal');
 // reflection coefficient is phi² times V_i times (-(phi), v_1,...,v_4)_j.
 const linear=[neg(F),...v];
 const R=basis.map((e,j)=>e.map((x,k)=>add(x,neg(mul(F2,mul(V[k],linear[j]))))));
 for(let j=0;j<5;j++)for(let k=0;k<5;k++){
   if(!eq(form(R[j],R[k]),form(basis[j],basis[k])))throw Error('orthogonal');
   let rev=R[j].reduce((out,a,l)=>out.map((x,h)=>add(x,mul(a,R[l][h]))),Array(5).fill(O));
   if(!rev.every((x,h)=>eq(x,basis[j][h])))throw Error('reflection involution');
   forms++;
 }
 for(let j=0;j<i;j++) if(eq(dot(v,vs[j]),mul(I(2n),F))){
   adjacent++;
   if(!eq(form(V,[I(2n),...vs[j]]),O))throw Error('right angle');
 }
}
if(adjacent!==720)throw Error('degree');
let traces=0;
for(const [d,a,b] of [[0n,1n,0n],[0n,2n,0n],[2n,1n,1n],[3n,1n,1n]]){
 const A=([i,j],[k,l])=>[i+k,j+l], N=([i,j])=>[-i,-j], M=([i,j],[k,l])=>[i*k+d*j*l,i*l+j*k];
 const m=[a,b], e=[1n,0n], z=[0n,0n]; 
 let prev=[[2n,0n],z], cur=[z,e];
 let mprev=[5n,0n], mcur=A(e,m);
 if(!eq(mcur,[1n+a,b]))throw Error('t1');
 for(let n=2;n<=120;n++){
   const v=[A(N(M(m,cur[1])),N(prev[0])), A(A(cur[0],M(m,cur[1])),N(prev[1]))];
   const t=A(e,A(A(M(v[0],v[0]),M(m,M(v[0],v[1]))),M(m,M(v[1],v[1]))));
   if(n===2){
     const expected=d===2n?[6n,2n]:d===3n?[5n,2n]:a===1n?[8n,0n]:[9n,0n];
     if(!eq(t,expected))throw Error('t2 '+String(t));
   }
   if(d===0n&&t[1]!==0n)throw Error('rational');
   prev=cur;cur=v;mprev=mcur;mcur=t;traces++;
 }
}
console.log(JSON.stringify({adjacent,forms,traces}));
