// Exact finite checks; this does not verify the Mellin estimates or limiting law.
function checkBoxes() {
  const assert = (ok, msg) => { if (!ok) throw Error(msg); };
  const fac = n => { let f=1n; for(let j=2;j<=n;j++)f*=BigInt(j); return f; };
  const primesTo = x => Array.from({length:x-1},(_,i)=>i+2).filter(n=>{
    for(let p=2;p*p<=n;p++) if(n%p===0)return false;
    return true;
  });
  let integers=0, selectedTags=0, repeated=0, cutAway=0;
  for (const N of [48,79,128,223]) {
    const primes=primesTo(4*N), tag={};
    for(const p of primes) {
      let b=1;while (2*b<=p)b*=2;
      tag[p]=[b,2*b]; // two tags, each of weight 1/2; both support intervals contain p
    }
    for(const y of [2,3,5,9]) {
      const counts=new Map();
      function walk(m,k,P) {
        if(k>0) {
          const K=2**k;
          if(P>4*N*K || P*K*4<N) { // first condition is P/K > 4N
            cutAway++;
            assert(m*4<N||m>4*N,"deleted a relevant tuple box");
          } else if(4*m>=N) {
            counts.set(m,(counts.get(m)||0n)+1n);
            selectedTags++;
          }
        }
        for(const p of primes) {
          if(m*p>4*N)break;
          if(p>y)for (const b of tag[p]) walk(m*p,k+1,P*b);
        }
      }
      walk(1,0,1);
      for(let m=Math.ceil(N/4);m<=4*N;m++) {
        let z=m,k=0,div=1n,valid=true;
        for(const p of primes) {
          if(z%p!==0)continue;
          if(p<=y){valid=false;break;}
          let r=0;while(z%p===0){z/=p;r++;}
          k+=r;div*=fac(r);
        }
        const expected=valid ? BigInt(2**k)*fac(k)/div : 0n;
        assert((counts.get(m)||0n)===expected,"partition / factorial identity");
        integers++;
        if(valid&&div>1n)repeated++;
      }
    }
  }
  return {integers,selectedTags,repeated,cutAway};
}
console.log(checkBoxes());
