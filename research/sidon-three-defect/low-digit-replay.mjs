// Exact checks of arbitrary coarse placements with distinct Sidon low digits.
function ok(xs) {
  if (new Set(xs).size !== xs.length) return false;
  const seen = new Set();
  for (let i=0;i<xs.length;i++) for(let j=0;j<i;j++) {
    const d=Math.abs(xs[i]-xs[j]); if(seen.has(d))return false; seen.add(d);
  }
  return true;
}
let cases=0,pairs=0;
for(const p of [3,5,7,11,17,31,101,257]) {
  const b=Array.from({length:p},(_,i)=>2*p*i+i*i%p);
  if(!ok(b)) throw Error("Sidon micro-ruler");
  const D=b.at(-1),Q=2*D+1;
  for(let t=0;t<50;t++){
    const blocks=b.map((_,i)=>t===0?0:t===1?i%2:((i*i+31*t*i+17*t)% (3+t)));
    const x=b.map((v,i)=>Q*blocks[i]+v);
    if(!ok(x))throw Error("collision");
    pairs+=p*(p-1)/2; cases++;
  }
}
if(ok([0,1,2]))throw Error("negative control");
console.log({cases,pairs});
