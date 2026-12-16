// Exact residual colour symmetry census. Run: node signed-cover-symmetry.mjs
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


const intersection=(a,b)=>[...a].filter(x=>b.has(x));
const vs=Array.from({length:128},(_,i)=>i).filter(x=>!parity(x&15));
const local=tets.map(t=>{
 const c=t.map(i=>colors[i]);
 let tab=Array.from({length:16},(_,s)=>c.reduce((a,x,k)=>a^((s>>k)&1?x:0),0));
 if(new Set(tab).size!==16)throw Error("vertex dependence");
 return tab;
});
const ridge=edges.map(([i,j])=>{
 const e=intersection(adj[i],adj[j]), v=e.flatMap(k=>e.filter(l=>l>k&&adj[k].has(l)).map(l=>[k,l]));
 const C=[colors[i],colors[j]], E=e.map(k=>colors[k]);
 if(e.length!==5||v.length!==5)throw Error("not a pentagon");
 const sign=span([...C,...E.map(x=>128^x)]);
 return {i,j,e,v,C,E,sign,involution:C[0]^C[1],bstab:span(C),estab:E.map(x=>span([...C,x])),vstab:v.map(r=>span([...C,...r.map(k=>colors[k])]))};
});
function firstPass(G){
 const H=new Set(G);
 return !local.some(T=>![3,5,9].some(s=>T.every((c,m)=>!H.has(c)||!parity(s&m))))
 &&!ridge.some(R=>H.has(R.involution)&&G.some(h=>R.sign.has(128^h)));
}
function path(c,i,j){
 const available=colors.map(a=>!parity(a&c)),prev=new Map([[i,null]]),todo=[i];
 for(const a of todo)for(const b of adj[a])if(available[b]&&!prev.has(b)&&!(a===i&&b===j)&&!(a===j&&b===i)){prev.set(b,a);todo.push(b);}
 if(!prev.has(j))return null;
 const q=[j];while(q.at(-1)!==i)q.push(prev.get(q.at(-1)));return q;
}
function hits(G){
 const H=new Set(G), cs=chars(H), out=[];
 for(const r of ridge){
  const {i,j,e,v,C,E,estab,vstab,bstab}=r;
  if(intersection(H,bstab).length!==1||estab.some(a=>intersection(H,a).length!==1))continue;
  let loc=vstab.map(s=>intersection(H,s));
  if(loc.some((L,k)=>L.length!==1&&(L.length!==2||!L.includes(colors[v[k][0]]^colors[v[k][1]]))))continue;
  const B=span([...G,...C]), D=span([...B,...E]);
  const n=A=>D.size/span([...B,...A]).size;
  const cell=[n([]),E.reduce((s,x)=>s+n([x]),0),v.reduce((s,t)=>s+n(t.map(k=>colors[k])),0)];
  if(cell[0]-cell[1]+cell[2]!==2)continue;
  for(const c of cs){
   if(C.some(x=>parity(c&x))||E.some(x=>!parity(c&x)))continue;
   let q=path(c,i,j);
   if(q){out.push({i,j,c,cell,q,loc});break;}
  }
 }
 return out;
}
function quotient(G){
 const H=new Set(G);
 const layers=[[[]],vertices,edges,tris,tets];let A1=0,nCross=0;
 const cells=layers.map((layer,d)=>layer.reduce((s,t)=>{
   const S=span(t.map(i=>colors[i])), size=intersection(H,S).length,n=2**(7-d)*size/H.size;
   if(!Number.isInteger(n))throw Error("orbit cardinality");
   if(d===4){
     const all=t.reduce((s,i)=>s^colors[i],0);
     if(size===2&&H.has(all))A1+=n;
     if(size===4){if(!H.has(all))throw Error("tangent pairing");nCross+=n;}
   }return s+n;
 },0));
 const chi=cells.reduce((a,x,i)=>a+(-1)**i*x,0);
 const burnside=G.reduce((total,g)=>total+layers.reduce((s,layer,d)=>s+(-1)**d*2**(7-d)*layer.filter(t=>span(t.map(i=>colors[i])).has(g)).length,0),0);
 if(burnside!==chi*G.length)throw Error("Burnside Euler mismatch");
 return {chi,A1,nCross};
}

const check=(b,m)=>{if(!b)throw Error(m);};
const csv=s=>[...s].sort((a,b)=>a-b).join(",");
const occurs=new Set(local.flat());
const free=vs.filter(a=>!occurs.has(a));
check(csv(free)==="15,48,63,127","free involutions");
const sphereExcluded=vs.filter(a=>a&&firstPass([0,a])&&hits([0,a]).length);
check(csv(sphereExcluded)==="21,42,85,106","sphere witnesses");
for(const h of [63,127]){
  const rep=x=>Math.min(x,x^h);
  const choices=vs.filter(a=>a&&a!==h&&a===rep(a));
  check(choices.length===31,"residual order");
  const anti=choices.filter(a=>!occurs.has(a)&&!occurs.has(a^h));
  const fixed=choices.filter(a=>!anti.includes(a));
  check(csv(anti)===(h===63?"15":""),"anti-symplectic possibilities");
  const positive=choices.filter(a=>{
    const G=[...span([h,a])];
    return firstPass(G)&&!G.some(x=>sphereExcluded.includes(x))&&quotient(G).chi%4===0;
  });
  check(csv(positive)===(h===63?"15,26,64,79,86,89,90":"15,26,37,48,63"),"preserving candidates");
  const triples=[];
  for(const a of positive)for(const b of positive)if(a<b&&b<rep(a^b)&&positive.includes(rep(a^b))){
    const k=rep(a^b), G=span([h,a,b]);
    check(G.size===8&&!firstPass([...G]),"rank-three preimage passes local test");
    const vertex=tets.findIndex((_,i)=>![3,5,9].some(s=>local[i].every((c,m)=>!G.has(c)||!parity(s&m))));
    const r=ridge.find(R=>G.has(R.involution)&&[...G].some(g=>R.sign.has(128^g)));
    check(vertex>=0||r,"missing local witness");
    triples.push({residual:[a,b,k],lift:csv(G),facetVertex:vertex>=0?tets[vertex]:null,nonorientableFixedRidge:r?[r.i,r.j]:null,reverser:r?[...G].find(g=>r.sign.has(128^g)):null});
  }
  check(triples.length===(h===63?3:2),"closed triples");
  const branch=rep(64);
  const postBranch=positive.filter(a=>a!==branch);
  console.log(JSON.stringify({h,nontrivialInvolutions:choices.length,fixingPoints:fixed.length,possibleNegating:anti,possiblePreservingBeforeBranchTest:positive,possiblePreservingAfterBranchTest:postBranch,triples},null,2));
}
