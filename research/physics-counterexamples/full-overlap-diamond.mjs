// Exact polynomial sign on [0,1/4], no dependencies.
const assert=(condition)=>{if(!condition)throw Error("certificate failed")};
const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n));
const scale=(a,c)=>a.map(x=>x*c);
const mul=(a,b)=>a.reduce((s,x,i)=>add(s,[...Array(i).fill(0n),...scale(b,x)]),[]);
const pow=(a,n)=>n===0?[1n]:mul(a,pow(a,n-1));
const x=[0n,1n], k=[1n,2n,1n], v=[2n,1n];
const m=mul([1n,1n,1n],add(add(scale(mul(pow(k,2),v),2n),scale(mul(pow(x,2),v),-8n)),scale(mul(x,k),-1n)));
const p=add(pow(m,2),add(scale(mul(mul(mul(x,[1n,0n,-1n]),pow(k,3)),v),-64n),
                         scale(mul(mul(pow(x,4),pow(k,2)),pow(v,2)),-256n)));
assert(p.length===15);
const n=p.length-1;
const q=p.reduce((s,a,i)=>add(s,mul(scale(pow(x,i),a*4n**BigInt(n-i)),pow([1n,1n],n-i))),[]);
assert(q.length===15&&q.every(a=>a>0n));
assert(q[0]===4294967296n && q[n]===3598820964n);
assert(p.reduce((sum,a,i)=>sum+a*4n**BigInt(n-i),0n)===q[n]);
console.log("All 15 exact positivity coefficients:", q.map(String).join(", "));
