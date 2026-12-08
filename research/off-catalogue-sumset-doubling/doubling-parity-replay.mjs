// Finite replay of parity selection along doubling orbits, not of the density theorem.
const key=x=>x.join(",");
const set=xs=>new Set(xs.map(key));
const point=k=>k.split(",").map(Number);
const assert=(p,s)=>{if(!p)throw Error(s);};
const intersect=(a,b)=>new Set([...a].filter(x=>b.has(x)));
const dilated=(x,mod)=>x.map((n,i)=>mod&&i>0?(2*n)%mod:2*n);
function certify(U,mode,K,mod){
  const D=x=>key(dilated(point(x),mod));
  const up=E=>{
    const out=new Set();
    for(const x of E){const y=point(D(x));out.add(key(y));y[0]++;out.add(key(y));}
    return out;
  };
  const v=[U];
  for(let i=0;i<K;i++)v.push(mode==="forward"
    ?new Set([...U].filter(x=>v[i].has(D(x))))
    :intersect(U,up(v[i])));
  const parity=[new Set(),new Set()];
  for(let i=0;i<K;i++)for(const x of v[i])if(!v[i+1].has(x))parity[i%2].add(x);
  for(const C of parity)for(const x of C)assert(!C.has(D(x)),"forbidden doubling edge");
  assert(parity[0].size+parity[1].size+v[K].size===U.size,"partition");
  return {mode,size:U.size,K,leftover:v[K].size,colours:parity.map(c=>c.size)};
}
const forward=set(Array.from({length:361},(_,i)=>[i%19-9,Math.floor(i/19)-9])
 .filter(([x,y])=> (x<3||y>2) && (x>-6||y<0)));
const reverse=set(Array.from({length:89*16*16},(_,i)=>[Math.floor(i/256)-44,Math.floor(i/16)%16,i%16])
 .filter(([x])=>x<-9||(-3<=x&&x<=14)||x>=24));
console.log(JSON.stringify([certify(forward,"forward",4),certify(reverse,"reverse",4,16)]));
