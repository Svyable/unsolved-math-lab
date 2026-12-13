// Exact cross-check of the formal cubic coefficient calculation. No quadrature.
import assert from 'node:assert/strict';
const N=72;
const tree=[1n];
for(let n=1;n<=N;n++){
 let c=0n;
 for(let i=0;i<n;i++)for(let j=0;j<n-i;j++)c+=tree[i]*tree[j]*tree[n-1-i-j];
 tree.push(c);
}
function choose(n,k){
 let v=1n;
 for(let i=1n;i<=k;i++)v=v*(n-k+i)/i;
 return v;
}
let checks=0;
for(let n=0;n<=N;n++){
 const m=BigInt(n), scale=2n*8n**m;
 assert.equal((2n*m+1n)*tree[n],choose(3n*m,m)); checks++;
 assert(tree[n]<=scale); checks++;
}
// Also check the scaled series by independent power-series multiplication.
function mul(a,b){
 const r=Array(N+1).fill(0n);
 for(let i=0;i<=N;i++)for(let j=0;j+i<=N;j++)r[i+j]+=a[i]*b[j];
 return r;
}
for(const a of [0n,1n,2n,7n,19n]){
 const b=tree.map((c,n)=>c*a**BigInt(n)), cube=mul(mul(b,b),b);
 assert.equal(b[0],1n); checks++;
 for(let n=1;n<=N;n++){ assert.equal(b[n],a*cube[n-1]); checks++; }
}
console.log(`${checks} exact coefficient checks through order ${N}`);
