const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n));
const sc=(a,c)=>a.map(x=>x*c),mul=(a,b)=>a.reduce((s,x,i)=>add(s,[...Array(i).fill(0n),...sc(b,x)]),[]);
const pow=(a,n)=>n?mul(a,pow(a,n-1)):[1n],x=[0n,1n],op=[1n,1n],b=add(sc(x,28n),mul(x,pow(op,3)));
const p=add(add(sc(pow(b,2),-1n),sc(mul([3n,3n,-1n],b),28n)),sc(pow(op,2),-784n));
const n=p.length-1;
const q=p.reduce((s,a,i)=>add(s,mul(sc(pow([5n,8n],i),a*5n**BigInt(n-i)),pow(op,n-i))),[]);
if(n!==8||q.length!==9||q.some(x=>x<=0n)||q[0]!==237500000n||q[n]!==31897424n)throw Error("polynomial sign");
if(8n*13n**3n<=28n*5n**4n||8n*8n-8n*5n-25n>=0n)throw Error("endpoint arithmetic");
console.log(q.map(String));
