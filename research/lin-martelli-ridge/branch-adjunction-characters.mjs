// Exact colouring certificate for the chi=152 symplectic pi-orbifold.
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

const eq=(cond,msg)=>{if(!cond)throw Error(msg);};
const G=[0,63,64,127],H=new Set(G);
function check(test,msg){if(!test)throw Error(msg);}
const branch=64, t=63, s=127;
const stab=face=>span(face.map(i=>colors[i]));
const stabs=tets.map(stab);
const seen=new Set(stabs.flatMap(k=>[...k]));
const free=Array.from({length:64},(_,a)=>a).filter(a=>a&&
 !parity(a&15)&&!seen.has(a)&&!seen.has(a^branch));
check(free.length===1&&free[0]===t,"unique oriented free colour involution downstairs");
check(stabs.every(k=>!k.has(t)&&!k.has(s)),"free on intermediate quotient");
check(stabs.filter(k=>k.has(branch)).length===300,"branch corner count");
check(edges.filter(e=>stab(e).has(branch)).length===60,"branch ridge count");
check(tets.every(f=>f.reduce((a,i)=>a^colors[i],0)!==branch),"no isolated points");
check((t&15)===15,"diagonal projection on the product");
const cols=colors.map(x=>x&15);
const merged=new Set(tets.filter(f=>new Set(f.map(i=>cols[i])).size===4).map(f=>{
 const a=[...f].sort((i,j)=>cols[i]-cols[j]).map(i=>i%10);
 if(![a[0]-a[1],a[2]-a[3]].every(d=>[1,9].includes(Math.abs(d))))
    throw Error("nonvertex decagon labels");
 return a.join(",");
}));
check(merged.size===100,"all 100 product vertices present");
check(tets.filter(f=>new Set(f.map(i=>cols[i])).size===4).every(f=>!stab(f).has(16)&&!stab(f).has(32)&&!stab(f).has(48)),"unbranched over base fixed points");

function compDel(V,ds){
 const s=new Set(V);let c=0;
 while(s.size){const a=s.values().next().value;s.delete(a);c++;const q=[a];
 for(const x of q)for(const y of adj[x])if(!ds.has(Math.min(x,y)*120+Math.max(x,y))&&s.delete(y))q.push(y);
 }return c;
}
const data=ridge.filter(r=>r.involution===64).map(R=>{
 const B=span([...G,...R.C]),D=span([...B,...R.E]);
 const ori=chars(H).filter(c=>R.C.every(x=>!parity(c&x))&&R.E.every(x=>parity(c&x)));
 const n=128/D.size;return {R,ori,n,N:D.size/B.size,key:R.i*120+R.j};
});

const opt=data.filter(d=>d.ori.length===2);
const rows=[]; const graph=[];
for(const c of chars(H)){
 const a=data.filter(d=>d.ori.includes(c));if(!a.length)continue;
 const V=vertices.flat().filter(i=>!parity(c&colors[i]));
 const ds=new Set(a.map(s=>s.key));
 const r=new Map();let k=0;
 for(const x of V)if(!r.has(x)){
  const q=[x];r.set(x,k);
  for(const i of q)for(const j of adj[i])if(V.includes(j)&&!r.has(j)&&!ds.has(Math.min(i,j)*120+Math.max(i,j))){q.push(j);r.set(j,k);}
  k++;
 }
 const lin=Array(k).fill(0n);
 for(const d of a){
  const idx=opt.indexOf(d);
  let val=idx<0?1n:((1n<<BigInt(idx+1))^BigInt(d.ori[0]===c));
  lin[r.get(d.R.i)]^=val;lin[r.get(d.R.j)]^=val;
 }
 rows.push({c,k,list:lin.filter(x=>x)});
 graph.push({c,V,k,a,r,ds});
}
const M=rows.flatMap(r=>r.list),piv=new Map();
for(let v of M){while(v>1n){let k=v.toString(2).length-1;if(!piv.has(k)){piv.set(k,v);v=0n;break;} v^=piv.get(k);}if(v===1n)throw Error("unexpected inconsistent parity");}
let w=0n;for(let i=1;i<=opt.length;i++){let v=piv.get(i);if(!v)continue;let x=(v&w)^v&1n,a=0;while(x){a^=1;x&=x-1n;}if(a)w|=1n<<BigInt(i);}

check(opt.length===40&&piv.size===40&&w===1759218604440n,"unique solution");
const target=d=>d.ori.length===1?d.ori[0]:d.ori[Number((w>>BigInt(opt.indexOf(d)+1))&1n)];
const details=[], flows=new Map();
for(const {c,V,k,a,r,ds} of graph){
 const base=compDel(V,new Set());
 const dim=a.length-k+base;
 const chosen=a.filter(d=>target(d)===c);
 const deg=Array(k).fill(0);
 for(const d of chosen){deg[r.get(d.R.i)]++;deg[r.get(d.R.j)]++;}
 // The active marked graph is one cycle (possibly with isolated vertices).
 if(chosen.length){
  check(dim===1&&chosen.length===15&&deg.every(x=>x===0||x===2),"active character cycle");
  // Orient the cycle, prescribe flow ±1, then route all divergence inside
  // the deleted-edge components along spanning trees.
  const inc=Array.from({length:k},()=>[]);
  for(const [i,d] of chosen.entries()){
   inc[r.get(d.R.i)].push(i);inc[r.get(d.R.j)].push(i);
  }
  const used=new Set(), flow=new Map(), net=Array(120).fill(0);
  let u=r.get(chosen[0].R.i);
  while(true){
   const i=inc[u].find(x=>!used.has(x));
   if(i===undefined)break;
   used.add(i);
   const {R,key}=chosen[i];
   const a=r.get(R.i),b=r.get(R.j),forward=a===u;
   check(a!==b,"unexpected loop");
   flow.set(key,forward?1:-1);net[R.i]+=flow.get(key);net[R.j]-=flow.get(key);
   u=forward?b:a;
  }
  check(used.size===15,"single active cycle");
  const seen=new Set(),V0=new Set(V);
  for(const a of V)if(!seen.has(a)){
   const queue=[a], parents=new Map();seen.add(a);
   for(const i of queue)for(const j of adj[i]){
    const key=Math.min(i,j)*120+Math.max(i,j);
    if(V0.has(j)&&!ds.has(key)&&!seen.has(j)){seen.add(j);parents.set(j,i);queue.push(j);}
   }
   for(const j of queue.slice(1).reverse()){
    const i=parents.get(j),key=Math.min(i,j)*120+Math.max(i,j);
    flow.set(key,j<i?-net[j]:net[j]);net[i]+=net[j];net[j]=0;
   }
  }
  flows.set(c,flow);
  check(net.every(x=>x===0),"full-graph divergence vanished");
  check(a.every(d=>Math.abs(flow.get(d.key)||0)===1),"marked evaluations");
 }
 details.push({c,m:a.length,dim,selected:chosen.length});
}
check(details.reduce((s,v)=>s+v.dim,0)===24,"rank");
check(details.filter(x=>x.selected).map(x=>x.c).join(",")==="27,30,39,45","active characters");
const surfaces=data.reduce((s,d)=>s+d.n,0);
check(surfaces===100&&data.filter(d=>d.N===16).length===20,"component counts");


console.log(JSON.stringify({parityRank:piv.size,surfaces,rank:24,orientationAssignments:16,details}));

// All orientable native ridge components in the smooth quotient,
// with exact integer comparisons after multiplying evaluations by 4.
const q2=quotient(G);
check(q2.chi===152&&!q2.A1&&!q2.nCross,"smooth base");
const ridgeHist={},extraPerMask={}, squarePartners=[...flows.keys()].map(c=>c^15);
let visible=0,branchCount=0;
for(const R of ridge){
 const ori=chars(H).filter(c=>R.C.every(x=>!parity(c&x))&&R.E.every(x=>parity(c&x)));
 if(!ori.length)continue;
 const {i,j}=R,key=i*120+j;
 const B=span([...G,...R.C]),D=span([...B,...R.E]),count=128/D.size;
 const f=D.size/B.size,e=R.E.reduce((s,x)=>s+D.size/span([...B,x]).size,0),
       v=R.v.reduce((s,kl)=>s+D.size/span([...B,...kl.map(k=>colors[k])]).size,0);
 const negChi=e-f-v;
 check(!ori.some(c=>squarePartners.includes(c)),"square correction invisible");
 const amount=ori.map(c=>flows.get(c)?.get(key)??0).reduce((s,t)=>s+Math.abs(t),0);
 check(f*amount<=4*negChi,"ridge adjunction");
 ridgeHist[negChi]=(ridgeHist[negChi]??0)+count;
 if(R.involution===64){branchCount+=count;check(amount===1&&f*amount===4*negChi,"branch saturation");}
 else if(negChi>0){
  // The sole allowed character is active, and the edge is a bridge
  // after deleting the branch marks. Its coefficient cannot change
  // upon adding any circulation vanishing at the branch marks.
  check(ori.length===1&&amount===1&&f*amount===4*negChi,"extra saturation");
  const c=ori[0],b=graph.find(x=>x.c===c);
  check(b&&!b.ds.has(key)&&compDel(b.V,new Set([...b.ds,key]))===b.k+1,"forced bridge");
  extraPerMask[c]=(extraPerMask[c]??0)+count;
 } else {
  check(ori.length===1&&[51,60].includes(ori[0])&&amount===0,"torus directions");
 }
 visible+=count;
}
check(JSON.stringify(ridgeHist)==='{"0":20,"2":120,"4":20}'&&visible===160&&branchCount===100,"native ridge census");
check(JSON.stringify(extraPerMask)==='{"27":10,"30":10,"39":10,"45":10}',"extra genus-two forced directions");
console.log(JSON.stringify({signedPatterns:16,branchCount,nativeRidges:visible,ridgeHist,forcedExtra:extraPerMask,squarePartners},null,2));

export {span, parity, ridge, G, colors, adj, data, target, flows, check};
