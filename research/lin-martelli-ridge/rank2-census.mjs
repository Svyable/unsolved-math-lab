// Exact rank-two symmetry and mirror-wall census. Run: node rank2-census.mjs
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
const Hs=[[21,42,64],[21,42,79]].map(span);
const chars=H=>Array.from({length:128},(_,c)=>c).filter(c=>[...H].every(h=>!parity(c&h)));
function comp(V){let s=new Set(V),cc=0;while(s.size){cc++;let v=s.values().next().value;s.delete(v);let q=[v];for(const a of q)for(const b of adj[a])if(s.delete(b))q.push(b);}return cc;}


const intersection=(a,b)=>[...a].filter(x=>b.has(x));
const vs=Array.from({length:128},(_,i)=>i).filter(x=>!parity(x&15));
const mkGroups=(dim)=>{let S=[[0]];for(let i=0;i<dim;i++){
 const out=new Map();
 for(const a of S)for(const b of vs)if(!a.includes(b)){let V=[...span([...a,b])].sort((a,b)=>a-b);out.set(V.join(","),V);}
 S=[...out.values()];
}return S;};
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
const one=mkGroups(1).filter(firstPass);
const two=mkGroups(2).filter(firstPass);
const oneHits=one.map(G=>[G,hits(G)]).filter(([G,R])=>R.length);
const twoRows=two.map(G=>{
 let witness=oneHits.find(([J])=>J.every(x=>G.includes(x)));
 let direct=hits(G);
 return {G,sub:witness?.[0][1]??null,R:direct[0]??null,n:direct.length,...quotient(G)};
});

function quotientFacet(G){
 const out=[];
 for(let i=0;i<120;i++){
  const ns=[...adj[i]], S=span([...G,colors[i],...ns.map(j=>colors[j])]), seen=new Set;
  let b1=0, orientable=false;
  for(let c=0;c<128;c++)if(!parity(c&colors[i])&&G.every(h=>!parity(c&h))){
   const z=[...S].reduce((a,x,j)=>a+(BigInt(parity(c&x))<<BigInt(j)),0n);
   if(seen.has(z))continue;seen.add(z);
   let sel=ns.filter(j=>parity(c&colors[j]));
   if(sel.length===ns.length)orientable=true;
   if(sel.length)b1+=comp(sel)-1;
  }
  let B=span([...G,colors[i]]);
  out.push({i,color:colors[i],cells:S.size/B.size,components:128/S.size,b1,orientable});
 }return out;
}
const expect=[21,42,85,106];
if(one.length!==31||two.length!==47||oneHits.length!==4||oneHits.some(([G],i)=>G[1]!==expect[i]))throw Error("changed census");
for(const [G,W] of oneHits){
 const [h0,h]=G;
 const Q=quotient(G);
 if(Q.chi!==504||Q.A1||Q.nCross)throw Error("involution quotient invariants");
 const {i,j,c,cell,q:cycle,loc}=W[0];
 const rim=ridge.find(R=>R.i===i&&R.j===j);
 const group=span([...G,...rim.C]), support=span([...group,...rim.E]);
 const orient=span([...group,...rim.E.map(t=>128^t)]);
 if(orient.has(128)||[...support].some(x=>orient.has(x)===Boolean(parity(c&x))))throw Error("wrong signed lifts");
 const edgesSet=new Set();
 for(let k=0;k<cycle.length;k++){
   const x=cycle[k],y=cycle[(k+1)%cycle.length];
   if(!adj[x].has(y)||parity(c&colors[x])||parity(c&colors[y]))throw Error("dual cycle invalid");
   const key=Math.min(x,y)*120+Math.max(x,y);
   if(edgesSet.has(key))throw Error("not a simple cycle");
   edgesSet.add(key);
 }
 if(!edgesSet.has(i*120+j)||cell[0]!==support.size/group.size)throw Error("invalid pairing");
 console.log(JSON.stringify({involution:h,facetColours:rim.C,ridge:[i,j],character:c,cell,cycle,cornerStabilizers:loc,pairingAbs:cell[0],quotient:Q}));
}
const ruled=twoRows.filter(x=>x.sub), afterSphere=twoRows.filter(x=>!x.sub);
const todd=afterSphere.filter(x=>x.chi%4!==0), kept=afterSphere.filter(x=>x.chi%4===0);
if(ruled.length!==12||afterSphere.length!==35||todd.length!==8||kept.length!==27||afterSphere.some(x=>x.R||x.nCross))throw Error("changed rank-two classification");
const free=kept.filter(x=>!x.A1&&x.chi===272);
const smooth=kept.filter(x=>!x.A1&&x.chi!==272);
if(free.length!==1||smooth.length!==1||kept.some(x=>x.chi%4))throw Error("unexpected quotient types");
if(ridge.some(r=>free[0].G.includes(r.involution)))throw Error("unexpected fixed ridge");
const f0=quotientFacet([0]).filter(x=>x.orientable);
const f2=kept.flatMap(x=>quotientFacet(x.G).filter(f=>f.orientable));
if(f0.length!==20||f0.some(x=>x.b1!==15)||Math.min(...f2.map(x=>x.b1))!==2)throw Error("facet hypersurface counts");
console.log(JSON.stringify({rankTwoLocalPass:two.length,toddExcluded:todd.map(({G,chi,A1})=>({G,chi,A1})),removed:ruled.map(x=>[x.G,x.sub]),remaining:kept.map(({G,chi,A1})=>({G,chi,A1})),free:free[0].G,pureBranch:smooth[0].G,orientableMirrorTypesUpstairs:f0.length,minimumOrientableMirrorB1Upstairs:15,orientableMirrorTypesInRemainingQuotients:f2.length,minimumOrientableMirrorB1InRemainingQuotients:2}));
