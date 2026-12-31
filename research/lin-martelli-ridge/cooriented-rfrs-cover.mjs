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
let tested=0;
function recur(rs,next,n){
 if(rs.length===n){if(rank(rs)===n){check(audit(rs)[0]>0,"proper subspace fails");tested++;}return;}
 for(let a=next;a<16;a++)recur(rs.concat(a),a+1,n);
}
for(let k=1;k<4;k++)recur([],1,k);
const rows=[[0,1,10,11],[0,10,20,30],[1,11,20,30]], center=[1,0,1];
const parityBits=rs=>rs.reduce((u,i)=>u^(1n<<BigInt(i)),0n);
check((parityBits(rows[0])^parityBits(rows[1]))===parityBits(rows[2]),"2-plane");
for(let i=0;i<3;i++){const v=center[i];check(rows[i].includes(v)&&rows[i].every(j=>j===v||adj[v].has(j))&&rows[i].reduce((a,j)=>a^colors[j],0)===0,"dangerous");}
const I2=[[1,0],[0,1]], mul2=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((q,x,k)=>q+x*b[k][j],0)));
const twists=[[0,1,1],[1,0,1],[1,1,0]].map(s=>s.reduce((m,e)=>mul2([[0,1],[1,e?-1:1]],m),I2));
for(const u of twists)check(JSON.stringify(mul2(u,u))===JSON.stringify(I2),"double cover recurrence");
console.log({edges,hurwitzCosets:c,oneSidedBefore:100,oneSidedAfter:0,rankBefore:7,rankAfter:11,properRowSets:tested,twists});
