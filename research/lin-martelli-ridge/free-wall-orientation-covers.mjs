// Exact dodecahedral mirror orientation-cover census for genuine free quotients.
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

function components(nodes){
 const unseen=new Set(nodes);let count=0;
 while(unseen.size){count++;const queue=[unseen.values().next().value];unseen.delete(queue[0]);
 for(const v of queue)for(const w of adj[v])if(unseen.delete(w))queue.push(w);}
 return count;
}
function row(G,i,twisted){
 const ns=[...adj[i]], B=span([...G,colors[i]]);
 const side=ns.map(j=>colors[j]^(twisted?128:0));
 const S=span([...B,...side]), seen=new Set();let b1=0, oriented=false;
 for(let c=0;c<(twisted?256:128);c++){
  if([...B].some(v=>parity(c&v)))continue;
  const values=side.map(v=>parity(c&v));
  const key=values.join('');if(seen.has(key))continue;seen.add(key);
  const selected=ns.filter((j,k)=>values[k]); if(selected.length===ns.length)oriented=true;
  if(selected.length)b1+=components(selected)-1;
 }
 if(seen.size!==S.size/B.size)throw Error("bad character count");
 return {b1,oriented,components:(twisted?256:128)/S.size};
}
const result=[];
for(const [name,G] of Object.entries({X:[0],U:[0,63],V:[0,127],W:[0,15,48,63]})){
 const buckets={twoSided:{},oneSided:{}};let min=Infinity;
 for(let i=0;i<120;i++){
  const a=row(G,i,false), b=row(G,i,true);
  if(!b.oriented||b.components!==a.components*(a.oriented?2:1)||b.b1!==(a.oriented?a.b1:2*a.b1-1))throw Error("orientation-cover duality");
  const H=a.oriented?buckets.twoSided:buckets.oneSided;
  H[b.b1]=(H[b.b1]??0)+b.components;
  min=Math.min(min,b.b1);
 }
 result.push({name,...buckets,min});
}
const expected=[{"name":"X","twoSided":{"15":40},"oneSided":{"11":80,"27":20,"29":10,"31":20,"33":10,"37":10,"41":10},"min":11},{"name":"U","twoSided":{"7":40},"oneSided":{"11":40,"15":40,"17":40},"min":7},{"name":"V","twoSided":{"7":40},"oneSided":{"11":40,"13":30,"15":30,"21":10,"23":10},"min":7},{"name":"W","twoSided":{},"oneSided":{"5":60,"7":80},"min":5}];
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("changed wall census");
console.log(JSON.stringify(result,null,2));
