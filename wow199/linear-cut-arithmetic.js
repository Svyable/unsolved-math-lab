// node linear-cut-arithmetic.js
// Verify the finite arithmetic examples in LINEAR-CUT-BARRIER.md.
// The prose proves the inequalities for all k,r,w; this is a cross-check.
const lower = k => Math.floor((7*k+2)/3)+1;
let cases=0, bounds=0, equality=0;
for(let k=2;k<=300;k++) {
  for(let r=0;2*k+r<lower(k);r++) {
    const s=2*k+r, m=s+2;
    if(!(r<k && k+1-r>r && 2*k+2-3*r>=k)) throw Error("slack");
    if(2*k+2-3*r===k){if(k<4 || k!==3*r-2)throw Error('equality'); equality++;}
    const gap = w => 2*(k-w)*(k+r)*m-k*(s-w)*(s-w-1);
    if(gap(r)!==2*(k*k*(r+3)-r*r*m)) throw Error("endpoint identity");
    if(gap(r)<=0) throw Error("endpoint positivity");
    for(let w=0;w<=r;w++) {
      if(gap(w)<gap(r)) throw Error("nonmonotone");
      cases++;
    }
    bounds++;
  }
}
console.log({bounds,cases,equality,examples:[2,3,4,5,10,30,100].map(k=>[k,lower(k)])});