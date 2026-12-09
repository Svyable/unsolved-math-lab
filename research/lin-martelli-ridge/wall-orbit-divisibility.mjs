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
const W=new Set(), graph=new Map();
const ctr=new Set(); let pcount=0;
for(let i=0;i<120;i++) {
 if(rank(nn[i].map(j=>colors[j]).concat(colors[i]))===rank(nn[i].map(j=>colors[j])))for(let x=0;x<128;x++)W.add(wall(i,x));
 for(const j of nn[i])if(j>i){
 const R=nn[i].filter(k=>adj[j].has(k)).map(k=>colors[k]);
 if(rank(R.concat(colors[i],colors[j]))!==rank(R))continue;
 pcount++;ctr.add(i);ctr.add(j);
 for(let x=0;x<128;x++){const a=wall(i,x),b=wall(j,x);graph.set(a+':'+b,[a,b,i,j,x]);}
 }
}

const A=[1,11,0,10],B=[10,0,20,50],C=[1,11,20,50], inStar=(v,w)=>w.every(j=>j===v||adj[v].has(j));
check(inStar(1,A)&&inStar(10,A)&&inStar(10,B)&&inStar(1,C),"common stabilizers");
check([A,B,C].every(w=>w.reduce((a,i)=>a^colors[i],0)===0),"loops in Gamma");
check(A.slice(-2).reverse().join()===B.slice(0,2).join()&&A.slice(0,-2).concat(B.slice(2)).join()===C.join(),"cancellation");
check(A.includes(1)&&A.includes(10)&&!B.includes(1)&&B.includes(10),"orientation vectors");
const M=[[0,20,115],[9,29,123],[64,73,124],[7,36,123],[9,38,119],[63,83,126],[5,25,119],[8,28,123],[62,92,124],[61,90,126],[66,96,124],[63,72,124],[3,12,123],[69,98,124],[2,32,127],[67,76,127],[6,35,119],[1,30,127],[4,13,115],[4,34,119],[61,81,127],[3,23,127],[60,80,124],[69,99,126],[68,77,124],[64,84,127],[65,85,124],[69,78,127],[1,31,119],[61,70,125],[65,74,125],[68,88,127],[62,82,125],[64,93,126],[66,86,125],[64,94,125],[6,15,123],[61,91,124],[4,24,123],[7,16,127],[6,26,115],[5,14,127],[7,37,119],[65,95,127],[0,19,127],[2,11,119],[67,87,125],[8,17,115],[3,33,115],[68,97,125],[0,39,119],[69,89,125],[66,75,126],[1,10,123],[2,22,115],[7,27,115],[62,71,126],[1,21,115],[60,79,127],[9,18,115]];
const used=new Set();
for(const [i,j,x] of M){
 const a=wall(i,x),b=wall(j,x),R=nn[i].filter(k=>adj[j].has(k)).map(k=>colors[k]);
 check(adj[i].has(j)&&rank(R.concat(colors[i],colors[j]))===rank(R),"independent pair");
 check(W.has(a)&&W.has(b)&&a!==b&&!used.has(a)&&!used.has(b),"disjoint one-sided endpoints");
 used.add(a);used.add(b);
}
check(pcount===80&&graph.size===320&&M.length===60&&used.size===120&&W.size===160,"counts");
console.log({pairTypes:pcount,oneSidedComponents:W.size,pairComponents:graph.size,matching:M.length});
