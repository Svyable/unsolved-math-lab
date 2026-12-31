// Exact projected adjunction test on every simple single-cone polygon of genus at least one.
// Incidence convention from mixed-genus-two.mjs.
const Z=[0,0], O=[1,0], F=[0,1], I=[-1,1], add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b], mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d], sum=v=>v.reduce(add,Z);
const dot=(x,y)=>sum(x.map((a,i)=>mul(a,y[i]))), qmul=(x,y)=>[[1,-2,-3,-4],[2,1,4,-3],[3,-4,1,2],[4,3,-2,1]].map(row=>sum(row.map((k,i)=>mul(x[i],k>0?y[k-1]:neg(y[-k-1])))).map(a=>a/2));
const p=[F,I,O,Z], qs=[[[2,0],Z,Z,Z],[F,O,Z,I],[F,O,Z,neg(I)],[F,Z,I,neg(O)],[F,neg(I),O,Z],[F,Z,I,O],[Z,Z,Z,[2,0]]]; qs.push(...qs.slice(1,6).map(q=>qmul(qs[6],q)));
const coords=[],colors=[],extra=[5,1,4,0,1,0];
for(let i=0;i<12;i++){let q=qs[i];for(let k=0;k<10;k++){let s=1-k%2; coords.push(q); colors.push(1<<(s+(i>=6?2:0)) ^ (extra[i%6]&1?16<<s:0) ^ (extra[i%6]&4?64:0));q=qmul(q,p);}}
const adj=coords.map(q=>new Set(coords.flatMap((r,j)=>String(dot(q,r))==="0,2"?[j]:[])));
const ext=t=>[...adj[t[0]]].filter(j=>j>t.at(-1)&&t.every(i=>adj[i].has(j)));
const vertices=colors.map((_,i)=>[i]), edges=vertices.flatMap(t=>ext(t).map(i=>[...t,i])), tris=edges.flatMap(t=>ext(t).map(i=>[...t,i])), tets=tris.flatMap(t=>ext(t).map(i=>[...t,i]));
const span=a=>{let s=new Set([0]);for(const x of a)for(const y of [...s])s.add(x^y);return s;};
const parity=x=>{let s=0;while(x){s^=1;x&=x-1;}return s;};
const chars=H=>Array.from({length:128},(_,c)=>c).filter(c=>[...H].every(h=>!parity(c&h)));
function comp(V){let s=new Set(V),cc=0;while(s.size){cc++;let v=s.values().next().value;s.delete(v);let q=[v];for(const a of q)for(const b of adj[a])if(s.delete(b))q.push(b);}return cc;}



const assert = (b,m="certificate failure")=>{if(!b)throw Error(m)};
assert(vertices.length===120&&edges.length===720&&tris.length===1200&&tets.length===600);
const tag=(i,j)=>Math.min(i,j)*120+Math.max(i,j);
const vec=seq=>new Map(seq.map((i,k)=>{const j=seq[(k+1)%seq.length];return [tag(i,j),i<j?1n:-1n]}));
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function normalize(w){const d=[...w.values()].reduce(gcd,0n);if(d>1n)for(const [l,y] of w)w.set(l,y/d);}
function put(w,B){
 for(const [k,v] of B){const n=w.get(k);if(n){
  const d=v.get(k), a=new Map([...w].map(([l,y])=>[l,y*d]));
  for(const [l,y] of v){const x=(a.get(l)||0n)-y*n;if(x)a.set(l,x);else a.delete(l);}
  w=a;normalize(w);
 }}
 if(!w.size)return false;
 normalize(w);
 B.set(Math.min(...w.keys()),w);
 return true;
}
function hasCone(seq){return vertices.some(([j])=>seq.every(i=>adj[j].has(i)));}


const LBASE=15000,DEN=16000;
const scaled=(w,k)=>new Map([...w].map(([i,z])=>[i,z*k]));
function reduce(w,B){
 for(const [k,v] of B){const n=w.get(k);if(n){
  const d=v.get(k);w=scaled(w,d);
  for(const [l,y] of v){const x=(w.get(l)||0n)-y*n;if(x)w.set(l,x);else w.delete(l);}
  normalize(w);
 }}
 return w;
}
function extreme(w,B){
 const r=reduce(w,B);
 // Remaining nonpivot edge coordinates define the complementary summand;
 // the chosen linear functional assigns zero to those coordinates.
 const d=r.get(DEN)||0n;
 if(!d)throw Error("no denominator");
 return Array.from({length:5},(_,j)=>{const a=-(r.get(LBASE+j)||0n),g=gcd(a,d)*(d<0n?-1n:1n);return [a/g,d/g];});
}
const H=span([63,89]),q=colors.map(c=>Math.min(...[...H].map(h=>h^c))),cost=(i,j)=>+(q[i]!==q[j]);
const bases=new Map();
for(const c of [91,103]){
 const vi=vertices.flat().filter(i=>parity(c&colors[i])), viSet=new Set(vi);
 const N=new Map();for(const t of tris.filter(t=>t.every(i=>viSet.has(i))))put(vec(t),N);
 const B=new Map(N);
 const links=[];
 for(const [i,j] of edges.filter(([i,j])=>q[i]===q[j]&&!viSet.has(i))){
  const side=[...adj[i]].filter(k=>adj[j].has(k));if(!side.every(k=>viSet.has(k)))continue;
  const seq=[side[0]];while(seq.length<5)seq.push(side.find(k=>!seq.includes(k)&&adj[seq.at(-1)].has(k)));
  const v=vec(seq); v.set(LBASE+links.length,1n);
  const r=reduce(v,B), low=[...r.keys()].filter(k=>k<LBASE);
  assert(low.length>0,"branch dependent"); B.set(Math.min(...low),r);links.push([i,j]);
 }
 assert(links.length===5);bases.set(c,B);
 let inspected=0, contained=0, violating=0, mixed=0;const coeffSet=new Set();let validSigns=new Set(Array.from({length:32},(_,i)=>i));
 for(const start of vi){
  function dfs(seq,k,cones){
   const last=seq.at(-1);
   for(const i of adj[last]){
    const n=k+cost(last,i);if(!viSet.has(i))continue;
    if(i===start){
     if(n<4||seq.length<4||seq[1]>=last)continue;
     const L=span(seq.map(j=>q[j])),chi=L.size*(4-n)/4;if(chi>0)continue;
     inspected++;
     const w=vec(seq);w.set(DEN,1n);const a=extreme(w,B);if(!a)continue;
     contained++;
     const nTerms=a.filter(([x])=>x!==0n).length;if(nTerms>=2)mixed++;
     const d=a.reduce((d,[,y])=>d*y,1n);
     const test=[...validSigns].filter(s=>{
      let ah=a.reduce((t,[x,y],j)=>t+x*(d/y)*BigInt((s>>j)&1?1:-1),0n);if(ah<0n)ah=-ah;
      return BigInt(L.size)*ah<=BigInt(4*(-chi))*d;
     });
     if(test.length<validSigns.size)violating++;
     validSigns=new Set(test);
     coeffSet.add(a.map(([x,y])=>x+"/"+y).join(","));
    }else if(seq.length<12&&i>start&&!seq.includes(i)) {const nc=cones.filter(j=>adj[i].has(j));if(nc.length)dfs([...seq,i],n,nc);}
   }
  }
  dfs([start],0,[...adj[start]]);
 }
 assert(inspected===2990 && contained===2990 && mixed===0 && violating===0 && validSigns.size===32 && coeffSet.size===11,'unexpected single-character census');
 console.log({c,links,inspected,contained,mixed,violating,validSigns:validSigns.size,coeffs:[...coeffSet]});
}

const v=vertices.flat().filter(i=>[91,103].every(c=>parity(c&colors[i]))),vs=new Set(v);
let count=0,both=0,coupled=0,restrict=0;
for(const first of v){
 function dfs(seq,k,cones){
  const last=seq.at(-1);
  for(const i of adj[last]){
   if(!vs.has(i))continue;const n=k+cost(last,i);
   if(i===first){
    if(n<4||seq.length<4||seq[1]>=last)continue;
    const L=span(seq.map(j=>q[j])),chi=L.size*(4-n)/4; if(chi>0)continue;
    count++;
    const aa=[91,103].map(c=>{const w=vec(seq);w.set(DEN,1n);return extreme(w,bases.get(c));});if(aa.some(a=>!a))continue;
    both++;
    if(aa.every(a=>a.some(([x])=>x!==0n)))coupled++;
    const a=aa.flat(),d=a.reduce((d,[,y])=>d*y,1n);
    const max=a.reduce((t,[x,y])=>t+(x<0n?-x:x)*(d/y),0n);
    if(BigInt(L.size)*max>BigInt(4*(-chi))*d)restrict++;
   }else if(seq.length<12&&i>first&&!seq.includes(i)){const next=cones.filter(j=>adj[i].has(j));if(next.length)dfs([...seq,i],n,next);}
  }
 }
 dfs([first],0,[...adj[first]]);
}

assert(count===20 && both===20 && coupled===0 && restrict===0,'unexpected two-character census');
console.log({count,both,coupled,restrict});
