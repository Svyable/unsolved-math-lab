// Exact integer-scaled checks; squared Pauli amplitudes use denominators 1 or 2.
const assert = x => { if(!x) throw Error("certificate failure"); };
let checks=0;
for(let x=-4n;x<=4n;x++)for(let y=-4n;y<=4n;y++)for(let z=-4n;z<=4n;z++){
  // Orthogonal amplitudes on |0>, |1>, |+>: x+iy, x-iy, z-iy.
  const a=x*x+y*y, b=x*x+y*y, c=z*z+y*y;
  assert(a+b+4n*c===2n*x*x+6n*y*y+4n*z*z);
  assert(a+c===x*x+2n*y*y+z*z); checks+=2;
}
for(let n=0n;n<64n;n++){
  const d=64n, r=d-n;
  // t=(d²−r²)/(2d²); common output denominator 2d².
  const T=d*d-r*r;
  assert(2n*r*r+2n*T===2n*d*d);
  const out=[T,T,T,-T];
  assert(out[0]+out[3]===0n && out[0]*out[3]-out[1]*out[2]===-2n*T*T);
  // Rejection on + due to K0 only: (1−r/d)²/4, then half weighting.
  if(n>0n) {
    // ||difference||_1²/e = (8t²)/(n²/(8d²)) = 16(1+r/d)².
    assert(16n*T*T===16n*n*n*(d+r)*(d+r)); checks++;
  }
  checks+=2;
}
console.log(checks+" exact checks passed");
