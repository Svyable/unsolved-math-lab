
const P=a=>a.map(BigInt), A=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n));
const N=p=>p.map(x=>-x), M=(p,q)=>p.reduce((r,x,i)=>A(r,[...Array(i).fill(0n),...q.map(y=>x*y)]),[0n]);
const pow=(p,n)=>Array.from({length:n}).reduce(r=>M(r,p),[1n]), D=p=>p.slice(1).map((x,i)=>BigInt(i+1)*x);
const trim=p=>{let i=p.length;while(i>1&&p[i-1]===0n)i--;return p.slice(0,i);};
const c=n=>[P([n]),[1n]], add=([p,q],[v,w])=>[A(M(p,w),M(v,q)),M(q,w)], neg=([p,q])=>[N(p),q], sub=(x,y)=>add(x,neg(y)), mul=([p,q],[v,w])=>[M(p,v),M(q,w)], diff=([p,q])=>[A(M(D(p),q),N(M(p,D(q)))),M(q,q)];
const T=[P([3,3]),P([9,3,-2])], L=[P([0,1,1]),P([3,2])], T1=mul(L,diff(T)), T2=sub(mul(L,diff(T1)),T1);
const div=(a,b)=>[P([a]),P([b])];
const checks=[
 ["early slope",sub(mul(T,sub(c(1),T)),T1),0,12,10],
 ["middle T lower",sub(T,div(2,3)),12,13,10],
 ["middle T upper",sub(div(3,4),T),12,13,10],
 ["middle normalized slope",sub(div(1,3),T1),12,13,10],
 ["middle normalized curvature",add(T2,div(1,12)),12,13,10],
 ["late convexity",T2,13,30,10]
];
function mobius(p,a,b,d){
 p=trim(p);const n=p.length-1;return trim(p.reduce((r,k,i)=>A(r,M(pow(P([a,b]),i),pow(P([d,d]),n-i)).map(x=>x*k)),[0n]));
}
let count=0;
let tested=0;
for(const [name,[p],a,b,d] of checks){
 const coeff=mobius(p,a,b,d);
 if(!coeff.every(x=>x>0n))throw Error(name);
 tested+=coeff.length; console.log([name,coeff.length]);
}
if(tested!==51)throw Error("coefficient count");
console.log({tested});