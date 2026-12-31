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

// A witness is a partition into pairwise incompatible groups.  IDs are
// 128 * facet type + minimum colour in the corresponding star coset.
const partition=[[6016,12800],[904,1032,4736],[4608,5888,13952],[5760,13824],[4224,5504,13568],[8705,8833,12544],[8323,8451,12160],[8194,8322,12032],[768,896,3328],[388,516,2944],[644,772,4480],[7683,7811,11520],[780,908],[8835,9984,11264],[1036,2176,3456],[0,128],[4864,6144,12928],[1028,1156,3584],[1024,1152],[3840,5120,13184],[7809,8960,10240],[7682,8834,12672],[7937,8065,11776],[1164,2304],[8,1160,4992],[7939,9088,10368],[7808,7936,11648],[12,140,2560],[7810,7938],[8066,9216,10496],[6272,13056],[136,1280],[8064,8192,11904],[512,640,4352],[8706,9856],[8579,8707,11136],[132,260,3968],[5248,13312],[5632,13696],[8450,8578,12288],[4,2432,3712],[7680,8832],[7681,10112,11392],[520,1664],[8067,8195,10624],[524,652,3072],[900,2048],[8193,9344],[776,1920,3200],[8577,9728,11008],[648,1792],[4096,5376,13440],[8449,9600,10880],[8321,9472,10752],[268,1408,2688],[256,384],[264,392,2816],[8320,8448],[396,1536],[8576,8704,12416]];
const used=new Set();let bound=0, tested=0, pairs=0, triples=0;
for(const C of partition){
  check(C.length===2||C.length===3,"group size");
  for(const a of C){check(W.has(a)&&!used.has(a),"partition endpoint");used.add(a);}
  for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
    check(incompatible.has(edge(C[i],C[j])),"incompatibility");tested++;
  }
  bound+=C.length-1;
  if(C.length===2)pairs++;else triples++;
}
check(W.size===160&&used.size===W.size&&types===220&&incompatible.size===580,"graph");
check(pairs===20&&triples===40&&tested===140&&bound===100,"bound");
console.log({wallComponents:W.size,incompatiblePairs:incompatible.size,pairs,triples,tested,lowerBound:bound});
