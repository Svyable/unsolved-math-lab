// node exact-check.mjs
const ok=x=>{if(!x)throw Error("arithmetic certificate failed")};
const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c;};
const pow=(a,n)=>{let v=[1n];for(let i=0;i<n;i++)v=mul(v,a);return v;};
const p=mul([0n,1n],pow([2n,1n],4)), q=mul([4n,1n],pow([1n,1n],4));
ok(p.map((a,i)=>a-q[i]).join(",")==="-4,-1,4,2,0,0");
ok(16n*5n===80n && 3n**4n===81n);
let ncheck=0;
for(let n=2n;n<=10000n;n++){
 ok(n*(n+2n)**4n-(n+4n)*(n+1n)**4n===2n*n**3n+4n*n*n-n-4n);
 ok(n*(n+2n)**4n>(n+4n)*(n+1n)**4n);
 // Strictly decreasing two-step log gap, integrated over [n,n+1].
 ok(n*(n+4n)>=(n+1n)*(n+2n));
 if(n>2n){
  // Hessian determinant test for the diagonal perturbation at identity.
  ok((n+6n)*n-(n+2n)**2n===2n*(n-2n));
  ok((n+6n)*n>(n+2n)**2n);
 }
 ncheck++;
}
console.log({ncheck,rankTwoCeilingFourth:"80/81"});
