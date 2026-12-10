const assert=(b,m)=>{if(!b)throw Error(m)};
function diff(A){
 const out=new Set();
 for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){
  const d=A[i]-A[j];if(out.has(d))return null;out.add(d);
 }
 return out;
}
let edits=0, zeroDeletion=0, positive=0, exact=0;
for(const [v,base] of [[7,[0,1,3]],[13,[0,1,3,9]],[21,[0,1,4,14,16]],[31,[0,1,3,8,12,18]],[57,[0,1,3,13,32,36,43,52]]]){
 const residues=new Set(base.flatMap(x=>base.filter(y=>y!==x).map(y=>(x-y+v)%v)));
 assert(residues.size===v-1&&base.length*(base.length-1)===v-1,"perfect core");
 const gap=base.map((x,i)=>(base[(i+1)%base.length]-x+v)%v);
 const g=Math.max(...gap), c=base[(gap.indexOf(g)+1)%base.length];
 assert(gap.filter(x=>x===g).length===1,"unique longest cyclic gap");
 const D=base.map(x=>(x-c+v)%v).sort((a,b)=>a-b);
 for(let d=1;d<g;d++)assert(diff(D).has(d),"prefix");
 const outs=Array.from({length:v},(_,i)=>i).filter(i=>!D.includes(i));
 for(let mask=0;mask<1<<D.length;mask++){
  const B=D.filter((_,i)=>mask>>i&1);
  if(B.length<2)continue;
  const k=D.length-B.length, old=diff(B), loss=Array.from({length:g-1},(_,i)=>i+1).filter(d=>!old.has(d)).length;
  const placements=outs.flatMap((x,i)=>[[x],...outs.slice(i+1).map(y=>[x,y])]);
  for(const E of placements){
   const A=[...B,...E].sort((a,b)=>a-b);
   if(!diff(A))continue;
   if(k===0)zeroDeletion++;
   let b=0, unpaid=0;
   for(let i=0;i<B.length;i++){
    const a=B[i],z=B[(i+1)%B.length], inside=t=>a<z?(a<t&&t<z):(t>a||t<z);
    if(E.some(inside))b++;else unpaid+=D.filter(t=>!B.includes(t)&&inside(t)).length;
   }
   const novel=A.slice(1).filter((x,i)=>x-A[i]<g&&(E.includes(x)||E.includes(A[i]))).length;
   const target=E.length+b-(k-unpaid)-1;
   assert(novel>=target,"short novel adjacent-edge count");
   assert(novel<=loss,"lost prefix buys every new short edge");
   assert(E.length+b<=k-unpaid+1+loss,"budget");
   if(target>0){positive++;if(target===novel)exact++}
   edits++;
  }
 }
}
assert(zeroDeletion===0&&positive>0,"controls");
console.log({successfulSurgeries:edits,zeroDeletion,positiveLowerBounds:positive,tightLocalCounts:exact});
