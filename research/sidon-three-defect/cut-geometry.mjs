// Exact tests of cut feasibility and deletion allowance.
const assert=(b,m)=>{if(!b)throw Error(m)};
function arcTable(v,A){
 const C=Array.from({length:(v+1)/2},()=>[]);
 for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
  const d=A[j]-A[i];
  if(d<=v/2)C[d].push(A[i]); else C[v-d].push(A[j]);
 }
 return C;
}
const wrap=(v,c,a,d)=>(c-a-1+v)%v<d;
const cuts=(v,A)=>Array.from({length:v},(_,i)=>i).filter(c=>arcTable(v,A).every((a,d)=>
  a.length<=1 || a.length===2 && wrap(v,c,a[0],d)!==wrap(v,c,a[1],d)));
const rotate=(v,c,A)=>A.map(x=>(x-c+v)%v).sort((a,b)=>a-b);
function sidon(A){
 const s=new Set();
 for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
  let d=A[j]-A[i];if(s.has(d))return false;s.add(d);
 }
 return true;
}
let cutTests=0,meridianTraps=0,deletionTests=0;
for(let v=5;v<=17;v+=2)for(let mask=1;mask<(1<<v);mask+=2){
 const A=Array.from({length:v},(_,i)=>i).filter(i=>mask>>i&1);
 if(A.length>6)continue;
 const C=cuts(v,A);
 for(let c=0;c<v;c++){assert(C.includes(c)===sidon(rotate(v,c,A)),"cut equivalence");cutTests++}
 if(!C.length&&arcTable(v,A).every(a=>a.length<=2))meridianTraps++;
}
const A=[0,1,2,4,7], table=arcTable(11,A);
const examples=[1,3,5].map(d=>Array.from({length:11},(_,i)=>i).filter(c=>wrap(11,c,table[d][0],d)!==wrap(11,c,table[d][1],d)));
assert(JSON.stringify(examples)==="[[1,2],[2,3,4,5,6,7],[0,1,3,4,5,6,7,8,9,10]]","triple trap");
assert(examples.every((a,i)=>examples.every((b,j)=>i===j||a.some(c=>b.includes(c)))),"pairwise intersections");
assert(!examples[0].some(c=>examples[1].includes(c)&&examples[2].includes(c)),"no common cut");
for(const [v,D] of [[7,[0,1,3]],[13,[0,1,3,9]]]){
 const T=arcTable(v,D);assert(T.slice(1).every(a=>a.length===1),"perfect difference set");
 const outside=Array.from({length:v},(_,i)=>i).filter(i=>!D.includes(i));
 for(let mask=0;mask<(1<<D.length);mask++){
  const B=D.filter((_,i)=>mask>>i&1);
  for(let i=0;i<outside.length;i++)for(let j=i;j<outside.length;j++){
   const E=i===j?[outside[i]]:[outside[i],outside[j]], all=[...B,...E].sort((a,b)=>a-b);
   for(const c of cuts(v,all)){
    const lin=rotate(v,c,all), core=rotate(v,c,D), add=new Set(rotate(v,c,E));
    for(let w=1;w<=v/2;w++){
     let newShort=0;
     for(let a=0;a<lin.length;a++)for(let b=a+1;b<lin.length;b++)
      if(lin[b]-lin[a]<=w&&(add.has(lin[a])||add.has(lin[b])))newShort++;
     let wraps=0;for(let d=1;d<=w;d++)if(wrap(v,c,T[d][0],d))wraps++;
     const maxNear=Math.max(...core.map(x=>core.filter(y=>0<Math.abs(y-x)&&Math.abs(y-x)<=w).length));
     assert(newShort<=wraps+(D.length-B.length)*maxNear,"deletion allowance");deletionTests++;
    }
   }
  }
 }
}
console.log({cutTests,meridianTraps,deletionTests});
