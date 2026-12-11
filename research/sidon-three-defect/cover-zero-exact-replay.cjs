// Exact replay of PR #29 holes_at_scales, cutoff floor(h/2).
function replay(){
 const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>y-x));
 const audit=(L,B,R,h)=>{
   const same=[...pairs(L),...pairs(B),...pairs(R)], A=[...L,...B,...R].sort((a,b)=>a-b), full=pairs(A), s=new Set(same),f=new Set(full),lim=Math.floor(h/2);
   const holes=Array.from({length:lim},(_,i)=>i+1).filter(d=>!s.has(d));
   const holesFull=Array.from({length:lim},(_,i)=>i+1).filter(d=>!f.has(d));
   const count=arr=>arr.reduce((m,d)=>(m[d]=(m[d]??0)+1,m),{}),multiplicity=count(full),internal=count(same);
   return {h,lim,holes,holesFull,internalUnique:same.length===s.size,sidon:full.length===f.size,collisions:Object.entries(multiplicity).filter(([d,n])=>n>1),crossOwnedStrictHoles:holes.filter(d=>f.has(d))};
 };
 const f1={L:[0,1],B:[15,19,22,28,43],R:[54,56]},f2={L:[2,10],B:[12,35,37,38,42],R:[45,51]};
 const fixtures=[f1,f2].map(({L,B,R})=>({L,B,R,results:[2,4,6,8,10,12,14,16,18].map(h=>audit(L,B,R,h))}));
 const counts={total:0,bad:0,zero:0,badZero:0};
 for(let a=1;a<=5;a++)for(let b=a+1;b<=5;b++)for(let c=6;c<=10;c++)for(let d=c+1;d<=10;d++){
  const v=audit([a],[b,c],[d],2);
  counts.total++;counts.bad+=!v.sidon;counts.zero+=!v.holes.length;counts.badZero+=!v.sidon&&!v.holes.length;
 }
 if(counts.total!==100||counts.bad!==66||counts.zero!==16||counts.badZero!==14)throw Error("census mismatch");
 if(fixtures[1].results[7].holes.length||fixtures[1].results[7].sidon||!fixtures[1].results[7].internalUnique)throw Error("fixture mismatch");
 // Exhaust all subsets through N=12 and all contiguous three-part partitions.
 let cases=0,valid=0,nonSidonStrictZero=0;
 for(let N=1;N<=12;N++)for(let mask=0;mask<2**N;mask++){
  const A=Array.from({length:N},(_,i)=>i).filter(i=>mask&(1<<i));
  for(let i=0;i<=A.length;i++)for(let j=i;j<=A.length;j++){
   let L=A.slice(0,i),B=A.slice(i,j),R=A.slice(j);
   let same=new Set([...pairs(L),...pairs(B),...pairs(R)]), all=pairs(A),full=new Set(all),is=all.length===full.size;
   for(let H=0;H<N;H++){
    cases++;
    let strict=0,global=0,cross=0;
    for(let d=1;d<=H;d++){strict+=!same.has(d);global+=!full.has(d);}
    const c=[...L.flatMap(x=>B.map(y=>y-x)),...L.flatMap(x=>R.map(y=>y-x)),...B.flatMap(x=>R.map(y=>y-x))];
    cross=c.filter(d=>d<=H).length;
    if(is){if(strict!==global+cross)throw Error("identity mismatch");valid++}
    else if(strict===0&&H>0)nonSidonStrictZero++;
   }
  }
 }
 return {counts,fixtures,cases,valid,nonSidonStrictZero};
}
console.log(JSON.stringify(replay(), null, 2));
