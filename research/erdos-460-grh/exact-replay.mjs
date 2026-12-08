// Finite arithmetic replay, not a check of the GRH estimate.
function run() {
  const assert = (ok, msg) => { if (!ok) throw Error(msg); };
  const gcd = (a, b) => b ? gcd(b, a % b) : Math.abs(a);
  function primesUpTo(N) {
    return Array.from({length:N-1}, (_,j)=>j+2)
      .filter(n => { for(let j=2;j*j<=n;j++) if(n%j===0)return false; return true; });
  }
  function rough(n, y, primes) {
    return !primes.some(p => p <= y && n % p === 0);
  }
  let decompositions=0, masks=0, energies=0;
  for (const x of [50,100,257,499]) {
    const primes=primesUpTo(x);
    for (const y of [2,3,5,7,11,17]) {
      const direct=new Set(), rebuilt=new Set();
      for(let n=1;n<=x;n++) if(rough(n,y,primes)) direct.add(n);
      rebuilt.add(1);
      for(let s=1;s<=Math.floor(x/y);s++) {
        if(!rough(s,y,primes)) continue;
        let largest=1;
        for(const p of primes) if(s%p===0) largest=p;
        for(const p of primes) {
          if(s*p>x) break;
          if(p>y&&p>=largest) {
            assert(!rebuilt.has(s*p),"nonunique largest-prime decomposition");
            rebuilt.add(s*p);
          }
        }
      }
      assert(direct.size===rebuilt.size&&[...direct].every(n=>rebuilt.has(n)), "rough decomposition");
      decompositions++;
      for(let q=1;q<=40;q++) {
        if(primes.some(p=>p>y&&q%p===0)) continue;
        const units=Array.from({length:q},(_,a)=>a).filter(a=>gcd(a,q)===1);
        const phi=BigInt(units.length), Q=BigInt(q), K=BigInt(direct.size);
        const h=Array(q).fill(0n);
        for (const n of direct) h[n%q]++;
        let residueEnergy=0n;
        for(let a=0;a<q;a++) {
          let prefix=0n;
          for(let d=0;d<q;d++) {
            prefix+=(gcd(a-d,q)===1 ? Q : 0n)-phi;
            assert(-Q*phi<=prefix&&prefix<=Q*phi,"centered mask exceeds period mass");
            masks++;
          }
          assert(prefix===0n,"mask mean is not one");
          if(gcd(a,q)!==1) assert(h[a]===0n,"rough integer in a nonunit class");
          const numer=Q*(phi*h[a]-(gcd(a,q)===1?K:0n));
          residueEnergy+=numer*numer;
        }
        const charEnergy=phi*units.reduce((sum,a)=>sum+h[a]*h[a],0n)-K*K;
        assert(residueEnergy===Q*Q*phi*charEnergy,"Parseval normalization");
        energies++;
      }
    }
  }
  return {decompositions,masks,energies};
}
console.log(run());
