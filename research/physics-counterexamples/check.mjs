// node check.mjs
const check = (b) => { if (!b) throw Error("certificate failed"); };
const wt = (x) => { let k = 0; while (x) { k += x & 1; x >>>= 1; } return k; };
let cases = 0;
for (let n = 2; n <= 9; n++) {
  const size = 1 << n, all = size - 1;
  for (const [a,b] of [[0n,1n],[1n,10n],[1n,3n],[1n,2n]]) {
    const total = b ** BigInt(n), independent = Array.from({length:size}, (_, x) => {
      const k = BigInt(wt(x));
      return a ** k * (b-a) ** (BigInt(n)-k);
    });
    const lo = -(a ** BigInt(n)), hi = a ** BigInt(n-1) * (b-a);
    const make = (t) => independent.map((m,x) => m + ((n-wt(x)) % 2 ? -t : t));
    for (const [t, endpoint] of [[lo,0n],[hi,a ** BigInt(n-1)*b]]) {
      const m = make(t);
      check(m.every(x => x >= 0n) && m.reduce((x,y)=>x+y,0n) === total);
      check(m[all] === endpoint);
      for (let omitted = 1; omitted < size; omitted <<= 1)
        for (let x = 0; x < size; x++)
          if (!(x & omitted))
            check(m[x]+m[x|omitted] === independent[x]+independent[x|omitted]);
      cases++;
    }
    check(make(lo-1n).some(x=>x<0n) && make(hi+1n).some(x=>x<0n));
  }
}
if (typeof console !== "undefined") console.log(cases + " exact endpoint checks passed");
