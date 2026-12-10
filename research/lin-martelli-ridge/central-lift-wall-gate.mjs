// Exact right-angled Coxeter representation checks.
const Z=[0,0], O=[1,0], F=[0,1], I=[-1,1], add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b], mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d], sum=v=>v.reduce(add,Z);
const dot=(x,y)=>sum(x.map((a,i)=>mul(a,y[i]))), qmul=(x,y)=>[[1,-2,-3,-4],[2,1,4,-3],[3,-4,1,2],[4,3,-2,1]].map(row=>sum(row.map((k,i)=>mul(x[i],k>0?y[k-1]:neg(y[-k-1])))).map(a=>a/2));
const p=[F,I,O,Z], qs=[[[2,0],Z,Z,Z],[F,O,Z,I],[F,O,Z,neg(I)],[F,Z,I,neg(O)],[F,neg(I),O,Z],[F,Z,I,O],[Z,Z,Z,[2,0]]]; qs.push(...qs.slice(1,6).map(q=>qmul(qs[6],q)));
const coords=[],colors=[],extra=[5,1,4,0,1,0];
for(let i=0;i<12;i++){let q=qs[i];for(let k=0;k<10;k++){let s=1-k%2; coords.push(q); colors.push(1<<(s+(i>=6?2:0)) ^ (extra[i%6]&1?16<<s:0) ^ (extra[i%6]&4?64:0));q=qmul(q,p);}}
const adj=coords.map(q=>new Set(coords.flatMap((r,j)=>String(dot(q,r))==="0,2"?[j]:[])));


const D=(g,h)=>g^h^(((g&1)&& (h&2))?4:0);
const A=(g,h)=>g^h^(((g&1)&& (h&1))?4:0);
function assert(b){if(!b)throw Error("check");}
const I8=[0,1,2,3,4,5,6,7];let tables=0;
for(const [mul,expected] of [[D,3],[A,2]]){
  let odd=0;
  for(const x of I8)for(const y of I8)for(const z of I8){assert(mul(mul(x,y),z)===mul(x,mul(y,z)));tables++;}
  for(let mask=1;mask<256;mask+=2){
    const H=I8.filter(x=>mask>>x&1);
    if(!H.includes(4)||!H.every(x=>H.every(y=>H.includes(mul(x,y)))))continue;
    const proj=[...new Set(H.map(x=>x&3))];
    const possible=!proj.some(x=>mul(x,x)===4);
    let actual=0;
    for(let f=16;f<256;f+=2)if(f&16)
      if(H.every(x=>H.every(y=>((f>>mul(x,y))&1)===(((f>>x)^(f>>y))&1))))actual++;
    assert(Boolean(actual)===possible);
    if(actual){assert(proj.length<=2);odd++;}
  }
  assert(odd===expected);
}
const span=L=>L.reduce((u,a)=>new Set([...u,...[...u].map(x=>x^a)]),new Set([0]));
let sides=0,wall=0,sideComb=0,wallEdges=0,gens=0,maxgens=0;
for(let i=0;i<120;i++){
 const U=span([...adj[i]].map(j=>colors[j])), V=span([colors[i],...U]);
 const comps=128/V.size;
 wall+=comps; sideComb+=V.size;
 wallEdges+=adj[i].size*128/4;
 const gg=1+V.size*(adj[i].size-2)/4;
 gens+=gg*comps;maxgens=Math.max(maxgens,gg);
 if(U.has(colors[i]))sides+=comps;
}
const result={tables,chambers:128,edges:120*64,faces:coords.reduce((z,_,i)=>z+adj[i].size,0)*16,walls:wall,oneSided:sides,wallEdges,wallLoopEquations:gens,maxPerWall:maxgens};
console.log(JSON.stringify(result));

const pcount=x=>{let z=0;for(;x;x&=x-1)z^=1;return z};
const known=new Map(coords.map((x,i)=>[JSON.stringify(x),i]));
const units=coords.filter(v=>v.every(x=>x[1]===0)&&
   ((v.filter(x=>x[0]!==0).length===1&&v.every(x=>[0,2,-2].includes(x[0])))||
    v.every(x=>Math.abs(x[0])===1)));
assert(units.length===24);
const co=Array(120).fill(-1);let c=0;
for(let i=0;i<120;i++)if(co[i]<0){for(const h of units){const j=known.get(JSON.stringify(qmul(coords[i],h)));assert(co[j]===-1);co[j]=c;}c++;}
assert(c===5);
const local=co.map((_,i)=>{
 const f=j=>colors[j]|((co[j]<4?1<<co[j]:0)<<7);
 const ns=span([...adj[i]].map(f));
 const z=f(i), out=[];
 for(let v of ns)if((v&127)===0)out.push([v>>7,0]);
 for(let v of ns)if(((v^z)&127)===0)out.push([(v^z)>>7,1]);
 return out;
});
const allBits=span(colors.map((v,j)=>v|((co[j]<4?1<<co[j]:0)<<7)));
assert(allBits.size===2048);
assert(local.every(P=>!P.some(([v,z])=>v===0&&z===1)));
const results={pairs:0,dihedralRejected:0,abelianRejected:0,minD:120,minA:120,dihedralHistogram:{},abelianHistogram:{}};
for(let a=1;a<16;a++)for(let b=1;b<16;b++)if(a!==b){
 let d=0,k=0;results.pairs++;
 for(const S of local){
   const P=S.map(([u,z])=>[pcount(a&u)|pcount(b&u)<<1,z]);
   if(!P.some(([v,z])=>v===0&&z===1))continue;
   if(P.some(([v])=>v===3))d++;
   if(P.some(([v])=>(v&1)!==0))k++;
 }
 if(d)results.dihedralRejected++;if(k)results.abelianRejected++;
 results.minD=Math.min(results.minD,d);results.minA=Math.min(results.minA,k);
 results.dihedralHistogram[d]=(results.dihedralHistogram[d]??0)+1;
 results.abelianHistogram[k]=(results.abelianHistogram[k]??0)+1;
}
console.log(JSON.stringify(results));
assert(results.pairs===210&&results.dihedralRejected===210&&results.abelianRejected===210);
assert(results.minD===52&&results.minA===52);
