// Exact certificate for the quotient sphere obstruction. Run: node quotient_spheres.mjs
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

const J=span([21]), ii=40,jj=102, ch=47;
const ee=[...adj[ii]].filter(k=>adj[jj].has(k));
const vv=ee.flatMap(k=>ee.filter(l=>l>k&&adj[k].has(l)).map(l=>[k,l]));
eq([colors[ii],colors[jj],...ee.map(k=>colors[k])],[34,40,1,17,4,8,20],"involution witness colors");
eq(vv,[[39,49],[39,103],[49,91],[91,92],[92,103]],"involution corners");
eq([...J].every(x=>!parity(x&ch)),true,"involution character descends");
eq([colors[ii],colors[jj],...ee.map(k=>colors[k])].map(x=>parity(x&ch)),[0,0,1,1,1,1,1],"involution orientation character");
const bb=span([...J,colors[ii],colors[jj]]);
const dd=span([...bb,...ee.map(k=>colors[k])]);
const nn=ks=>dd.size/span([...bb,...ks.map(k=>colors[k])]).size;
eq([dd.size,nn([]),ee.map(k=>nn([k])),vv.map(nn)],[64,8,[4,4,4,4,4],[2,4,4,2,2]],"involution sphere cells");
eq(ee.every(k=>!span([colors[ii],colors[jj],colors[k]]).has(21)),true,"involution edge isotropy");
eq(vv.map(([k,l])=>span([colors[ii],colors[jj],colors[k],colors[l]]).has(21)?colors[k]^colors[l]:0),[0,21,21,0,0],"involution tangent isotropy");
eq(tets.some(t=>t.reduce((s,k)=>s^colors[k],0)===21),false,"no isolated quotient points");
const cycle2=[102,62,72,14,4,44,106,66,76,18,8,48,100,60,70,12,2,42,104,64,74,16,6,46,108,68,78,10,0,40];
const vals=new Map, key2=(i,j)=>Math.min(i,j)*120+Math.max(i,j);
for(let k=0;k<cycle2.length;k++){
 const a=cycle2[k],b=cycle2[(k+1)%cycle2.length];
 eq(adj[a].has(b)&&!parity(ch&colors[a])&&!parity(ch&colors[b]),true,"involution cocycle support");
 vals.set(key2(a,b),a<b?1:-1);
}
for(let v=0;v<120;v++){
 let s=0; for(let w of adj[v])s+=(v<w?1:-1)*(vals.get(key2(v,w))||0);
 eq(s,0,"involution facet boundary "+v);
}
let reps=new Set(), integral2=0;
for(const x of dd)if(!reps.has(x)){
 for(const y of bb)reps.add(x^y);
 const orient=parity(ch&x)?-1:1;
 integral2+=orient*(parity(ch&x)?-1:1)*vals.get(key2(ii,jj));
}
eq(integral2,8,"involution cocycle evaluation");
const layers=[[[]],vertices,edges,tris,tets];
let orbCells=layers.map((layer,d)=>layer.reduce((s,t)=>s+(span(t.map(i=>colors[i])).has(21)?2:1)*2**(6-d),0));
const intEuler=orbCells.reduce((s,n,d)=>s+(-1)**d*n,0);
const b1=chars(J).slice(1).reduce((s,c)=>s+comp(vertices.flat().filter(i=>parity(c&colors[i])))-1,0);
eq([intEuler,b1],[504,36],"involution quotient invariants");
eq(Hs.every(H=>H.has(21)),true,"both rank-three groups contain obstructed involution");
console.log("<21>: nonsingular branched quotient; chi 504, b1 36; sphere (8,20,14), evaluation +8, tangent-only isotropy.");
{
const H=Hs[0], i=110, j=111, c=51;
const e=[...adj[i]].filter(k=>adj[j].has(k));
const corners=e.flatMap(k=>e.filter(l=>l>k&&adj[k].has(l)).map(l=>[k,l]));
eq([coords.length,new Set(coords.map(String)).size,edges.length,tris.length,tets.length],[120,120,720,1200,600],"dual 600-cell counts");
eq([colors[i],colors[j]], [8,4],"ridge colors");
eq(e,[25,36,61,71,100],"ridge sides");
eq(corners,[[25,36],[25,71],[36,100],[61,71],[61,100]],"corners");
eq([...H].every(h=>!parity(h&c)),true,"character descends");
eq([colors[i],colors[j],...e.map(k=>colors[k])].map(a=>parity(c&a)),[0,0,1,1,1,1,1],"orientation character");
const B=span([...H,colors[i],colors[j]]);
const D=span([...B,...e.map(k=>colors[k])]);
const signed=span([...B,...e.map(k=>128^colors[k])]);
eq([B.size,D.size,signed.size,signed.has(128)],[32,128,128,false],"sheet connected and orientable");
const count=(ks)=>D.size/span([...B,...ks.map(k=>colors[k])]).size;
const F0=count([]), E0=e.map(k=>count([k])), V0=corners.map(ks=>count(ks));
eq([F0,E0,V0],[4,[2,2,2,2,2],[1,2,2,2,1]],"sphere cell counts");
eq(F0-E0.reduce((a,b)=>a+b,0)+V0.reduce((a,b)=>a+b,0),2,"sphere Euler");
for(const k of e)eq([...H].filter(h=>span([colors[i],colors[j],colors[k]]).has(h)),[0],"edge isotropy");
eq(corners.map(([k,l])=>[...H].filter(h=>h&&span([colors[i],colors[j],colors[k],colors[l]]).has(h)).map(h=>h===(colors[k]^colors[l])?"tangent":h)),[[],["tangent"],["tangent"],["tangent"],[]],"corner isotropy");
const cycle=Array.from({length:10},(_,k)=>k+110);
const entries=new Map, key=(i,j)=>Math.min(i,j)*120+Math.max(i,j);
for(let k=0;k<10;k++){
 const a=cycle[k],b=cycle[(k+1)%10];
 eq(adj[a].has(b)&&!parity(c&colors[a])&&!parity(c&colors[b]),true,"cycle edge");
 entries.set(key(a,b),a<b?1:-1);
}
for(let v=0;v<120;v++){
 let s=0;
 for(let w of adj[v])s+=(v<w?1:-1)*(entries.get(key(v,w))||0);
 eq(s,0,"cocycle facet boundary "+v);
}
let seen=new Set(), integral=0;
for(const x of D)if(!seen.has(x)){
 for(const y of B)seen.add(x^y);
 let orient=signed.has(x)?1:-1;
 integral+=orient*(parity(c&x)?-1:1)*entries.get(key(i,j));
}
eq(integral,4,"cocycle evaluation");
console.log("H_A: sphere with 4 faces, 10 edges, 8 vertices; cocycle evaluates +4; normal isotropy trivial.");
// Check the same ridge has genuine A1 encounters in H_B, so this proof does not transfer.
const J=Hs[1];
eq(corners.map(([k,l])=>{
 const a=[i,j,k,l].map(v=>colors[v]);return J.has(a.reduce((x,y)=>x^y,0));
}),[true,false,false,false,true],"H_B all-normal-and-tangent flips");
console.log("H_B: the same sheet encounters A1 points; no obstruction asserted.");
}
