// Independent census linking LB-008 to the rank-three square-zero sphere obstruction.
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
function comp(V){let s=new Set(V),cc=0;while(s.size){cc++;let v=s.values().next().value;s.delete(v);for(const a of [v]){} let q=[v];for(const a of q)for(const b of adj[a])if(s.delete(b))q.push(b);}return cc;}

const eq=(a,b,msg)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw new Error(msg+': '+JSON.stringify(a));};


function safeSpheres(H){
 const result=[];
 for(const [i,j] of edges){
  const A=[colors[i],colors[j]];
  const sides=[...adj[i]].filter(k=>adj[j].has(k)), corners=sides.flatMap(k=>sides.filter(l=>l>k&&adj[k].has(l)).map(l=>[k,l]));
  if([...H].some(h=>h&&span(A).has(h)))continue;
  if(sides.some(k=>[...H].some(h=>h&&span([...A,colors[k]]).has(h))))continue;
  if(corners.some(([k,l])=>[...H].some(h=>h&&h!==(colors[k]^colors[l])&&span([...A,colors[k],colors[l]]).has(h))))continue;
  const B=span([...H,...A]),D=span([...B,...sides.map(k=>colors[k])]), orient=span([...B,...sides.map(k=>128^colors[k])]);
  if(orient.has(128))continue;
  const count=ks=>D.size/span([...B,...ks.map(k=>colors[k])]).size;
  const f=count([]),e=sides.reduce((r,k)=>r+count([k]),0),v=corners.reduce((r,ks)=>r+count(ks),0);
  if(f-e+v!==2)continue;
  const matching=chars(H).filter(c=>A.every(v=>!parity(c&v))&&sides.every(k=>parity(c&colors[k])));
  result.push({i,j,f,e,v,matching,components:128/D.size});
 }
 return result;
}
function removeComp(V,marks){
 const S=new Set(V);let n=0;while(S.size){const a=S.values().next().value;S.delete(a);n++;const q=[a];for(const i of q)for(const j of adj[i])
   if(!marks.has(Math.min(i,j)*120+Math.max(i,j))&&S.delete(j))q.push(j);}
 return n;
}
function report(H){
 const spheres=safeSpheres(H),decomp=[];
 for(const c of chars(H)){
  const V=vertices.flat().filter(i=>!parity(c&colors[i]));
  const S=spheres.filter(s=>s.matching.includes(c));
  if(!S.length)continue;
  const marks=new Set(S.map(d=>d.i*120+d.j));
  const dim=S.length+comp(V)-removeComp(V,marks);if(dim>0)decomp.push([c,dim]);
 }
 return {spheres,decomp,rank:decomp.reduce((a,[,r])=>a+r,0)};
}

const A=Hs[0],B=Hs[1];
eq([...A].sort((a,b)=>a-b),[0,21,42,63,64,85,106,127],"LB-008 label");
const tally={};for(const T of tets){
 const cols=T.map(i=>colors[i]),st=[...span(cols)].filter(x=>A.has(x));
 tally[st.length]=(tally[st.length]??0)+1;
 if(st.length===2)eq(edgesIn(cols).filter(([a,b])=>(a^b)===st[1]).length,1,"simple normal turn");
}
function edgesIn(a){return a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));}
eq(tally,{1:100,2:500},"LB-008 stabilizers");
const cells=[[[]],vertices,edges,tris,tets].map(L=>L.reduce((a,x)=>a+128/span([...A,...x.map(i=>colors[i])]).size,0));
eq(cells,[16,960,3280,3400,1100],"LB-008 dual cell counts");
const b1=chars(A).slice(1).reduce((u,c)=>u+comp(vertices.flat().filter(i=>parity(c&colors[i])))-1,0);
eq(b1,22,"LB-008 b1");
const r=report(A),o=report(B);
eq(r.spheres.map(x=>[x.i,x.j]),Array.from({length:10},(_,i)=>[110+i,110+(i+1)%10].sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]),"LB-008 ten equatorial ridge spheres");
eq(r.spheres.map(({f,e,v,matching,components})=>[f,e,v,matching,components]),Array.from({length:10},()=>[4,10,8,[51],1]),"sphere geometry");
eq(r.decomp,[[51,1]],"sphere span");
eq(o.spheres.length,0,"other rank-three direct safe-ridge spheres");
console.log(JSON.stringify({cells,b1,spheres:r.spheres.length,rank:r.rank,otherSafeSpheres:o.spheres.length}));

