// Exact replay: all simple four-change polygons in each colour character.
// Geometry enumeration adapted from residual-isolated-resolutions.mjs in this directory.
// Exact isolated and mixed residual quotient census. Run with Node.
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

const stats=[];
for(const [a,blocks] of [[86,[94,109]],[89,[91,103]]]){
 const H=span([63,a]), q=colors.map(c=>Math.min(...[...H].map(h=>h^c)));
 const cost=(i,j)=>+(q[i]!==q[j]);
 for(const c of blocks){
  const vi=vertices.flat().filter(i=>parity(c&colors[i]));
  const T=tris.filter(t=>t.every(i=>vi.includes(i)));
  const N=new Map();for(const t of T)put(vec(t),N);
  const B=new Map(N),W=new Map(N),witnesses=[];let cycles=0;
  for(const start of vi){
   function dfs(seq,k){const last=seq.at(-1);
    for(const i of adj[last]){
     const next=k+cost(last,i);if(next>6||!vi.includes(i))continue;
     if(i===start){
      if(next>=4&&seq.length>=4&&seq[1]<last){
       const L=span(seq.map(j=>q[j])),chi=L.size*(4-next)/4;
       if(chi>=-2){cycles++;put(vec(seq),B);if(hasCone(seq)&&put(vec(seq),W))witnesses.push({seq,chi,orbit:L.size});}
      }
      continue;
     }
     if(seq.length<12&&i>start&&!seq.includes(i))dfs([...seq,i],next);
    }
   }
   dfs([start],0);
  }
  
 const branchLinks=[];
 for(const [i,j] of edges.filter(([i,j])=>q[i]===q[j]&&!vi.includes(i))){
  const side=[...adj[i]].filter(k=>adj[j].has(k)); if(!side.every(k=>vi.includes(k)))continue;
  const seq=[side[0]];while(seq.length<5)seq.push(side.find(k=>!seq.includes(k)&&adj[seq.at(-1)].has(k)));
  branchLinks.push({edge:[i,j],seq});
 }
 
 if(a===86) assert(W.size===N.size,"86 branch blocks should give rank zero");
 else {
  assert(B.size-N.size===10&&W.size===B.size&&witnesses.every(w=>w.chi===-2&&w.orbit===8),"89 genus-two rank");
  assert(branchLinks.length===5,"branch link count");
  for (let i=0;i<5;i++){
   const {seq}=branchLinks[i], P=witnesses[2*i+1].seq;
   const diff=vec(seq);
   for(const [k,v] of vec(P)){const x=(diff.get(k)||0n)-v;if(x)diff.set(k,x);else diff.delete(k);}
   assert(!put(diff,new Map(N)),"direct triangle-boundary subtraction");
   const normal=q[branchLinks[i].edge[0]], L=span(seq.map(j=>q[j]));
   assert(seq.length===5&&L.size===16&&!L.has(normal)&&seq.every((j,k)=>cost(j,seq[(k+1)%5])),"push-off orbit");
   const Bsupport=chars(H).filter(d=>!parity(d&normal)&&seq.every(j=>parity(colors[j]&d)));
   assert(Bsupport.length===1&&Bsupport[0]===c,"single branch character");
   const supp=chars(H).filter(d=>P.every(j=>parity(colors[j]&d)));
   const expected=c===91?[15,45,91,121]:[15,30,103,118];
   assert(String(supp)===String(expected),"surface character support");
   for(const d of [15,c===91?45:30]){
    const E=new Map();for(const t of tris.filter(s=>s.every(j=>parity(colors[j]&d))))put(vec(t),E);
    assert(!put(vec(P),E),"extra component must be zero");
   }
  }
 }
 
 if (a===89) {
  const d=c===91?121:118;
  const E=new Map();for(const t of tris.filter(s=>s.every(j=>parity(colors[j]&d))))put(vec(t),E);
  for(const w of witnesses.filter((_,i)=>i%2===1))assert(put(vec(w.seq),E),"complementary projections must be independent");
 }
 const initial=W.size;
 for(const {seq} of branchLinks)put(vec(seq),W);
 stats.push({a,c,cycles,rank:B.size-N.size,adjoined:W.size-initial,branchLinks,witnesses});
 }
}
console.log(JSON.stringify(stats,null,2));