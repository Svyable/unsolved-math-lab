// Exact right-angled Coxeter representation checks.
const Z=[0,0], O=[1,0], F=[0,1], I=[-1,1], add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b], mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d], sum=v=>v.reduce(add,Z);
const dot=(x,y)=>sum(x.map((a,i)=>mul(a,y[i]))), qmul=(x,y)=>[[1,-2,-3,-4],[2,1,4,-3],[3,-4,1,2],[4,3,-2,1]].map(row=>sum(row.map((k,i)=>mul(x[i],k>0?y[k-1]:neg(y[-k-1])))).map(a=>a/2));
const p=[F,I,O,Z], qs=[[[2,0],Z,Z,Z],[F,O,Z,I],[F,O,Z,neg(I)],[F,Z,I,neg(O)],[F,neg(I),O,Z],[F,Z,I,O],[Z,Z,Z,[2,0]]]; qs.push(...qs.slice(1,6).map(q=>qmul(qs[6],q)));
const coords=[],colors=[],extra=[5,1,4,0,1,0];
for(let i=0;i<12;i++){let q=qs[i];for(let k=0;k<10;k++){let s=1-k%2; coords.push(q); colors.push(1<<(s+(i>=6?2:0)) ^ (extra[i%6]&1?16<<s:0) ^ (extra[i%6]&4?64:0));q=qmul(q,p);}}
const adj=coords.map(q=>new Set(coords.flatMap((r,j)=>String(dot(q,r))==="0,2"?[j]:[])));

const check=(b,m)=>{if(!b)throw Error(m);};
check(coords.length===120&&adj.every(a=>a.size===12),"fixture");
const byKey=new Map(coords.map((v,i)=>[JSON.stringify(v),i]));
const units=coords.filter(v=>v.every(x=>x[1]===0)&&
   ((v.filter(x=>x[0]!==0).length===1&&v.every(x=>[0,2,-2].includes(x[0])))||
    v.every(x=>Math.abs(x[0])===1)));
check(units.length===24,"Hurwitz units");
const unitKeys=new Set(units.map(v=>JSON.stringify(v)));
for(const x of units)for(const y of units)check(unitKeys.has(JSON.stringify(qmul(x,y))),"unit closure");
const co=Array(120).fill(-1);let c=0;
for(let i=0;i<120;i++)if(co[i]<0){
 for(const h of units){const j=byKey.get(JSON.stringify(qmul(coords[i],h)));check(j!==undefined&&co[j]<0,"coset");co[j]=c;}
 c++;
}
check(c===5,"five cosets");
let edges=0;for(let i=0;i<120;i++)for(const j of adj[i])if(i<j){check(co[i]!==co[j],"independence");edges++;}
function rank(xs){const p=new Map();for(let x of xs){while(x){const h=31-Math.clz32(x);if(p.has(h))x^=p.get(h);else{p.set(h,x);break;}}}return p.size;}
function audit(rs){
 const co2=colors.map((x,i)=>rs.reduce((z,row,k)=>z|(((row>>co[i])&1)<<(7+k)),x));
 return [co2.filter((x,i)=>{const y=[...adj[i]].map(j=>co2[j]);return rank(y)===rank(y.concat(x));}).length,rank(co2)];
}
check(JSON.stringify(audit([]))==='[100,7]',"original one-sided count");
check(JSON.stringify(audit([1,2,4,8]))==='[0,11]',"full refinement");


function span(A){const u=new Set([0]);for(const a of A)for(const x of [...u])u.add(x^a);return [...u];}
const nn=adj.map(x=>[...x]), st=nn.map((row,i)=>span([i,...row].map(j=>colors[j])));
const wall=(i,x)=>i*128+Math.min(...st[i].map(y=>x^y));

const W=new Set(), incompatible=new Set(); let types=0;
const edge=(a,b)=>[Math.min(a,b),Math.max(a,b)].join(":");
for(let i=0;i<120;i++){
  const ns=span(nn[i].map(j=>colors[j]));
  if(ns.includes(colors[i]))for(let x=0;x<128;x++)W.add(wall(i,x));
}
for(let i=0;i<120;i++)for(const j of nn[i])if(j>i){
  const common=span(nn[i].filter(k=>adj[j].has(k)).map(k=>colors[k]));
  if(!common.includes(colors[i])&&!common.includes(colors[j]))continue;
  let present=false;
  for(let x=0;x<128;x++){
    const a=wall(i,x),b=wall(j,x);
    if(W.has(a)&&W.has(b)){incompatible.add(edge(a,b));present=true;}
  }
  if(present)types++;
}


const joint=[];
for(let i=0;i<120;i++)for(const j of nn[i])if(j>i){
  const K=nn[i].filter(k=>adj[j].has(k)),X=span(K.map(k=>colors[k]));
  if(X.includes(colors[i])&&X.includes(colors[j]))joint.push([i,j,new Set([i,j,...K])]);
}
check(joint.length===80,"joint stars");
const V=[1,2,3,4,5,6,7,8,9,30,31,32,33,34,35,36,37,38,39], G=new Map(V.map(i=>[i,new Set()]));let edgeCount=0;
for(const i of V){
 check(W.has(wall(i,0)),"one-sided");
 for(const j of V)if(i<j&&adj[i].has(j)){
  const K=nn[i].filter(k=>adj[j].has(k));let witness;
  for(const l of [i,j])for(let b=0;b<(1<<K.length)&&!witness;b++){
   const word=[l,...K.filter((_,t)=>b&(1<<t))];
   if(word.reduce((a,k)=>a^colors[k],0)!==0)continue;
   const pair=joint.find(([, ,S])=>word.every(k=>S.has(k)));
   if(pair)witness={word,pair};
  }
  if(!witness)continue;
  check(witness.word.includes(i)!==witness.word.includes(j),"unequal side actions");
  check(witness.word.every(k=>(k===i||adj[i].has(k))&&(k===j||adj[j].has(k))),"common wall membership");
  G.get(i).add(j);G.get(j).add(i);edgeCount++;
 }
}
check(V.length===19&&edgeCount===36,"core");
function color(verts){
 const active=new Set(verts), cs=new Map();let nodes=0;
 function go(){
  nodes++;if(cs.size===verts.length)return true;
  let chosen, best=-1, blocked;
  for(const a of verts)if(!cs.has(a)){
   const near=[...G.get(a)].filter(b=>active.has(b));
   const used=new Set(near.map(b=>cs.get(b)).filter(c=>c!==undefined));
   const score=1000*used.size+near.length;
   if(score>best){best=score;chosen=a;blocked=used;}
  }
  for(let c=0;c<3;c++)if(!blocked.has(c)){
   cs.set(chosen,c);if(go())return true;cs.delete(chosen);
  }
  return false;
 }
 return {possible:go(),nodes};
}
const bad=color(V);check(!bad.possible&&bad.nodes===106,"three colors impossible");
for(const i of V)check(color(V.filter(j=>j!==i)).possible,"delete-one red control");
console.log({vertices:V.length,edges:edgeCount,searchNodes:bad.nodes,deleteOneControls:V.length});

const incident = V.map(v => joint.filter(([i,j])=>i===v||j===v).length);
check(Math.min(...incident)===2,"each core wall sees an independent pair");
// Units 1,i,j,k and their negatives; bit 2 is sign.
const qm=(a,b)=>{
 const u=a&3,v=b&3;
 const minus=(u!==0&&v!==0&&(u===v||((u-v+3)%3===1)))?4:0;
 return (a&4)^(b&4)^minus^(u^v);
};
let subgroups=0, properCyclic=0, nonzeroChars=0;
const all=[0,1,2,3,4,5,6,7];
for(const a of all)for(const b of all)for(const c of all)
 check(qm(qm(a,b),c)===qm(a,qm(b,c)),"Q8 associativity");
for(let mask=1;mask<256;mask+=2){
 const A=all.filter(x=>mask&(1<<x));
 if(!A.every(a=>A.every(b=>A.includes(qm(a,b)))))continue;
 subgroups++;
 if(A.length===8)continue;
 const cyc=A.some(a=>{const s=new Set();let x=0;do{s.add(x);x=qm(x,a)}while(!s.has(x));return s.size===A.length;});
 check(cyc,"proper subgroup cyclic");properCyclic++;
}
for(let mask=2;mask<256;mask+=2){
 const w=x=>(mask>>x)&1;
 if(!all.every(a=>all.every(b=>w(qm(a,b))===(w(a)^w(b)))))continue;
 check(w(4)===0,"character kills central involution");nonzeroChars++;
}
check(subgroups===6&&properCyclic===5&&nonzeroChars===3,"quaternion audit");
console.log({quaternionCoreWalls:V.length,minIndependentPairs:Math.min(...incident),subgroups,properCyclic,nonzeroChars});

const pair=(a,b)=>incompatible.has(edge(a,b));
function no3(A,cap=2500){
  const n=A.length, masks=A.map(a=>A.reduce((v,b,j)=>v|(pair(a,b)?1<<j:0),0));let ticks=0;
  const pop=x=>{let a=0;for(;x;x&=x-1)a++;return a;};
  function dfs(t,x,y,z){
    if(!t)return true;
    if(++ticks>cap)return true;
    let j=-1, score=-1,ban=0;
    for(let a=t;a;a&=a-1){
      const k=31-Math.clz32(a&-a),m=masks[k];
      const b=(m&x?1:0)|(m&y?2:0)|(m&z?4:0);
      if(b===7)return false;
      const q=100*pop(b)+pop(m&t);
      if(q>score){j=k;score=q;ban=b;}
    }
    const b=1<<j; t^=b;
    if(!(ban&1)&&dfs(t,x|b,y,z))return true;
    if(x&&!(ban&2)&&dfs(t,x,y|b,z))return true;
    if(y&&!(ban&4)&&dfs(t,x,y,z|b))return true;
    return false;
  }
  return !dfs((1<<n)-1,0,0,0);
}

const families=[[0,3],[6,9]].map(([i,j])=>Array.from({length:20},(_,k)=>(k<10?i:j)*10+k%10));
const familyCert=families.map(A=>{
 const copies=new Map();
 for(let x=0;x<128;x++){const B=A.map(a=>wall(a,x));copies.set(B.join(","),B);}
 const graphs=[...copies.values()];
 for(const B of graphs){
  check(B.every(a=>W.has(a)),"one-sided family");
  check(B.reduce((n,a)=>n+B.filter(b=>pair(a,b)).length,0)===80,"forty unequal-side edges");
  check(no3(B),"family not three-colorable");
 }
 const support=new Set(graphs.flat()), common=graphs[0].filter(a=>graphs.every(B=>B.includes(a)));
 check(graphs.length===4&&support.size===50&&common.length===10,"four copies with common backbone");
 const seen=new Set(common);
 for(const B of graphs)for(const a of B)if(!common.includes(a)){check(!seen.has(a),"disjoint petals");seen.add(a);}
 return {support,common};
});
check(![...familyCert[0].support].some(a=>familyCert[1].support.has(a)),"two disjoint families");
console.log({families:2,graphs:8,graphSize:20,graphEdges:40,commonBackbones:familyCert.map(r=>r.common.map(a=>Math.floor(a/128)))});
