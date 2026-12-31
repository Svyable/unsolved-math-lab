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
const branchTypes={};
for(const R of ridge.filter(r=>r.involution===branch)){
 const B=span([...G,...R.C]),D=span([...B,...R.E]);
 const signed=span([...B,...R.E.map(x=>128^x)]);
 check(!signed.has(128),"branch surface orientability");
 const count=(C)=>D.size/span([...B,...C]).size;
 const faces=count([]),ed=R.E.reduce((a,x)=>a+count([x]),0),v=R.v.reduce((a,L)=>a+count(L.map(i=>colors[i])),0);
 const g=1-(faces-ed+v)/2;
 branchTypes[g]=(branchTypes[g]??0)+128/D.size;
}
check(branchTypes[2]===80&&branchTypes[3]===20&&Object.keys(branchTypes).length===2,"ramification surface genus census");
const b1=chars(H).slice(1).reduce((s,c)=>s+comp(vertices.flat().filter(i=>parity(c&colors[i])))-1,0);
check(b1===23,"rational first Betti number");
const Q=quotient(G);
check(Q.chi===152&&!Q.A1&&!Q.nCross,"smooth underlying type");
console.log(JSON.stringify({intermediateAction:t,diagonalOnProduct:t&15,productFixedPoints:merged.size,...Q,b1,b2:Q.chi+2*b1-2,branchGenusCounts:branchTypes}));
