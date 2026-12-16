// node research/physics-counterexamples/unequal-weight-diamond.mjs
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const transpose=a=>a[0].map((_,i)=>a.map(r=>r[i]));
const mul=(a,b)=>a.map(r=>transpose(b).map(c=>dot(r,c)));
const tr=a=>a.reduce((s,r,i)=>s+r[i],0n);
const det=a=>a.length===1?a[0][0]:a[0].reduce((s,x,i)=>s+(i%2?-1n:1n)*x*det(a.slice(1).map(r=>r.filter((_,j)=>j!==i))),0n);
function assert(test){if(!test)throw new Error("identity failure"); count++}
let count=0;
let fullRank=0;
for(let n=2n;n<=13n;n++)for(let m=1n;m<n;m++)for(let k=0n;k<=3n;k++)for(let h=-2n;h<=2n;h++) {
  const left=(v,a,b,c,d)=>[a*v[0]+b*v[2],a*v[1]+b*v[3],c*v[0]+d*v[2],c*v[1]+d*v[3]];
  for(const v of [[0n,0n,1n,0n],[2n,4n,3n,6n],[1n,1n,1n,2n],[1n,0n,0n,1n]]) {
    const l=left(v,0n,n+m,n-m,0n);
    const a=left(v,-k*(n-m)**2n,-2n*n*n*h,2n*n*n*h,-k*(n+m)**2n);
    const T=transpose([v,l,a]), B=mul(transpose(T),T);
    const J=[[0n,0n,1n],[0n,2n*k,0n],[1n,0n,0n]];
    const M=mul(mul(T,J),transpose(T));
    const MB=mul(J,B);
    assert(tr(M)===0n);
    assert(tr(mul(M,M))===tr(mul(MB,MB)));
    assert(tr(mul(mul(M,M),M))===-6n*k*det(B));
    if(v[0]*v[3]===v[1]*v[2])assert(det(B)===0n);
    if(k>0n&&det(B)>0n)fullRank++;
  }
  for(let d=1n;d<=5n;d++)for(let j=-d;j<=d;j++) {
    // x^2=(d^2-j^2)/d^2, z=j/d, c=m/n. Clear denominators.
    const a=m**4n*(d*d-j*j)+(2n*m*n*d-(n*n+m*m)*j)**2n;
    const b=(d*d-j*j)*(j*n-2n*m*d)**2n*n*n;
    assert(a*d*d-b===(j*n-m*d)**4n);
  }
}
assert(fullRank>0);
console.log(count+" exact checks; "+fullRank+" entangled controls with nonzero cubic determinant");
