// Exact census of chamber-centered sections and their homology character support.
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
const G=[0,15,48,63],H=new Set(G);
const epsilon=x=>parity(x&15);
const IDX=new Map(coords.map((q,i)=>[String(q),i]));
function getRings(){
 let seen=new Set(),out=[];
 const key=(i,j)=>120*Math.min(i,j)+Math.max(i,j);
 for(const [i,j] of edges)if(!seen.has(key(i,j))){
  let r=[i,j];
  for(let k=2;k<12;k++){
   let q=coords[r[k-1]].map((s,l)=>add(mul(F,s),neg(coords[r[k-2]][l])));
   let z=IDX.get(String(q));eq(z!==undefined,"ring recurrence");r.push(z);
  }
  eq(r[10]===i&&r[11]===j&&new Set(r.slice(0,10)).size===10,"ring period");
  r=r.slice(0,10);
  for(let k=0;k<10;k++){
   let a=r[k],b=r[(k+1)%10];
   eq(adj[a].has(b)&&!seen.has(key(a,b)),"overlapping ring edge");
   seen.add(key(a,b));
  }out.push(r);
 }
 eq(seen.size===720&&out.length===72,"ring census");return out;
}
function sheet(plus,minus){
 const signed=span([...G,...plus,...minus.map(x=>128^x)]);
 if(signed.has(128))return [];
 const group=[...signed].map(x=>x&127);
 const done=new Set(),results=[];
 for(let o=0;o<128;o++)if(!done.has(o)){
  const flip=new Map();
  for(const s of signed){let x=o^(s&127);flip.set(x,s>>7);done.add(x);}
  results.push({o,flip,N:group.length});
 }
 return results;
}
const ring=getRings();
const Rs=ridge.flatMap(R=>sheet(R.C,R.E).map(S=>({...S,R,gen:1+S.N/128})));
const Ds=ring.flatMap(r=>sheet([],r.map(i=>colors[i])).map(S=>({...S,r,gen:1+3*S.N/16})));
if(Rs.some(x=>!Number.isInteger(x.gen))||Ds.some(x=>!Number.isInteger(x.gen)))throw Error("bad polygon Euler");
function matRank(aa,p=101){
 const E=[];
 for(let v of aa){
  v=v.map(x=>(x%p+p)%p);
  for(const [i,a] of E)if(v[i]){let s=v[i];v=v.map((x,k)=>(x+p*p-s*a[k])%p);}
  let i=v.findIndex(x=>x);if(i<0)continue;
  let s=1;while(s*v[i]%p!==1)s++;
  E.push([i,v.map(x=>x*s%p)]);
 }
 return E.length;
}
const hist=a=>Object.fromEntries([...new Set(a)].sort((a,b)=>a-b).map(x=>[x,a.filter(w=>w===x).length]));

function sg([a,b]){
 const A=2*a+b,B=b;
 if(!A)return Math.sign(B);
 if(!B||Math.sign(A)===Math.sign(B))return Math.sign(A);
 const delta=A*A-5*B*B;
 eq(delta!==0,"irrational equality");
 return delta>0?Math.sign(A):Math.sign(B);
}

function planeCensus(){
 const N=120, D=coords.map(v=>coords.map(w=>dot(v,w)));
 const sq=x=>mul(x,x), scale=([a,b],k)=>[a*k,b*k];
 const z=x=>x[0]===0&&x[1]===0;
 const seen=new Map();let pairs=0;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
  const A=D[i][j];if(z(add(A,[4,0])))continue;
  pairs++;
  const poly=add([64,0],scale(sq(A),-4)), list=[];
  for(let k=0;k<N;k++){
   const B=D[i][k],C=D[j][k],cube=scale(mul(mul(A,B),C),2);
   if(z(add(poly,add(cube,scale(add(sq(B),sq(C)),-4)))))list.push(k);
  }
  seen.set(list.join(","),list);
 }
 const out=[];
 for(let B of seen.values()){
  let outside=[];const S=new Set(B);
  for(let i=0;i<N;i++)if(!S.has(i))outside.push(i);
  let viable=true,verts=[];
  for(let u=0;u<B.length;u++)for(let v=u+1;v<B.length;v++){
   let i=B[u],j=B[v],lim=add([4,0],D[i][j]);if(z(lim))continue;
   const viol=k=>sg(add(add(D[i][k],D[j][k]),neg(lim)))>0;
   if(B.some(viol))continue;
   verts.push([i,j]);
   if(outside.some(viol))viable=false;
  }
  out.push({B,viable,n:verts.length});
 }
 return {pairs,all:hist(out.map(x=>x.B.length)),viable:hist(out.filter(x=>x.viable).map(x=>x.B.length)),
         agree:out.filter(x=>x.viable).every(x=>ring.some(r=>[...r].sort((a,b)=>a-b).join(",")===x.B.join(",")))};
}
function dimensions(){
 const data=[];
 for(const c of chars(H)){
   const zero=vertices.flat().filter(i=>!parity(c&colors[i])),V0=new Set(zero);
   const es=edges.filter(([i,j])=>V0.has(i)&&V0.has(j)), ts=tris.filter(t=>t.every(i=>V0.has(i)));
   const key=(i,j)=>i*120+j, mp=new Map(es.map(([i,j],k)=>[key(i,j),k]));
   const boundary=ts.map(([i,j,k])=>{
    let a=es.map(()=>0);a[mp.get(key(i,j))]=1;a[mp.get(key(j,k))]=1;a[mp.get(key(i,k))]=-1;return a;
   });
   const b=es.length-zero.length+comp(zero)-matRank(boundary);
   const nr=Rs.filter(({R})=>R.C.every(x=>!parity(c&x))&&R.E.every(x=>parity(c&x))).length;
   const nd=Ds.filter(({r})=>r.every(i=>parity(c&colors[i]))).length;
   data.push({c,b,nr,nd});
 }
 return data;
}
const geom=planeCensus(), Q=quotient(G);
eq(geom.pairs===7080&&geom.all["4"]===450&&geom.all["6"]===200&&geom.all["10"]===72&&Object.keys(geom.viable).length===1&&geom.viable["10"]===72&&geom.agree,"centered section census");
eq(Q.chi===272&&!Q.A1&&!Q.nCross&&!ridge.some(r=>H.has(r.involution)),"free hyperbolic quotient");
const b1=chars(H).slice(1).reduce((s,c)=>s+comp(vertices.flat().filter(i=>parity(c&colors[i])))-1,0);
const b2=Q.chi-2+2*b1, data=dimensions(), sumdim=data.reduce((s,x)=>s+x.b,0), supp=data.filter(x=>x.nr||x.nd);
eq(b1===5&&b2===280&&sumdim===b2,"rational Betti dimension check");
eq(supp.reduce((s,x)=>s+x.b,0)===24&&data.filter(x=>x.b&&!x.nr&&!x.nd).length===16,"support rank");
eq(data.every(x=>data.find(y=>y.c===(x.c^15))?.b===x.b),"orientation-dual dimensions");
eq(data.filter(x=>x.b&&!x.nr&&!x.nd).every(x=>data.some(y=>y.c===(x.c^15)&&!y.nr&&!y.nd)),"complement not paired");
eq(Rs.length===20&&Rs.every(x=>x.gen===2)&&Ds.length===176,"surface census");
const gen=hist(Ds.map(x=>x.gen));eq(gen["4"]===96&&gen["13"]===40&&gen["25"]===40,"genus census");
console.log(JSON.stringify({geometry:geom,quotient:Q,b1,b2,ridgeSheets:20,decagonSheets:gen,
 characterDimensions:data,maximumSurfaceSpan:24,invisibleSignature:[128,128]}));
