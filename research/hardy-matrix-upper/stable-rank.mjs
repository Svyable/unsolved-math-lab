// Exact arithmetic behind the dimension-free stable-rank certificate.
import assert from "node:assert/strict";
const N=x=>[BigInt(x),1n], Q=(x,y)=>[BigInt(x),BigInt(y)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>[a*c,b*d], div=([a,b],[c,d])=>[a*d,b*c];
const lt=([a,b],[c,d])=>a*d<b*c;
const sq=x=>mul(x,x);
const r=Q(1,33), a0=sq(add(N(1),mul(N(2),r)));
const d0=add(Q(1,8),mul(Q(15,8),r));
const L=sub(Q(15,8),div(add(N(1),Q(30,39)),N(4)));
const hiSlope=add(N(4),mul(N(12),r));
assert(lt(mul(mul(N(2),hiSlope),d0),mul(L,a0)));
const loss=mul(d0,sq(a0));
const gain=div(N(1),mul(N(4),mul(add(N(1),mul(N(2),r)),add(N(1),div(r,N(2))))));
assert(lt(loss,gain));
assert(lt(loss,Q(231,1000))&&lt(Q(232,1000),gain));
const pmul=(a,b)=>{
 const c=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
 return c;
};
const U=[-1,0,1], U2=pmul(U,U), U3=pmul(U,U2), U4=pmul(U2,U2);
const rhs=pmul(pmul([1,-2,1],[1,-2,1]),[0,16,29,20,5]);
assert.deepEqual(rhs,rhs.map((_,i)=>(i===0?-16:i===1?16:0)-8*(U[i]??0)+2*(U2[i]??0)-(U3[i]??0)+5*U4[i]));
console.log("Dimension-free stable-rank 33 constants and quartic identity verified.");
