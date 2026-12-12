function replay(){
 const check=(ok,msg)=>{if(!ok)throw Error(msg)};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const pairs=A=>A.flatMap((a,i)=>A.slice(i+1).map(b=>[a,b]));
 let families=0,smallBudget=0,remainderBudget=0,beyond=0,triples=0,marks=0,pairDemands=0,capacityChecks=0,floorBudget=0,floorBeyond=0;
 const example={},floorExample={};
 function test(A,N){
   if(!A.every((a,i)=>A.slice(i+1).every(b=>gcd(a,b)===1)))return;
   const S=A.filter(a=>a*a<=N),P=pairs(A).filter(([a,b])=>a*b<=N);
   const D=A.reduce((d,a)=>d*BigInt(a),1n);
   const mass=xs=>xs.reduce((s,a)=>s+D/BigInt(a),0n);
   const budget=mass(S)<=D;
   const remainder=P.every(([a,b])=>mass(S.filter(c=>c!==a&&c!==b))<D);
   check(!budget||remainder,"small budget => local remainder");
   const loads=new Map(P.map(([a,b])=>[a+","+b,0]));
   let triple=false,excess=0,allFloor=true;
   for(let m=1;m<=N;m++){
     const active=A.filter(a=>m%a===0);
     const sd=active.filter(a=>a*a<=N);
     check(active.length-sd.length<=1,"at most one large");
     const raw=Math.max(active.length-1,0);excess+=raw;
     if(active.length>=3)triple=true;
     let cap=0;
     for(const [a,b] of pairs(active)){
       const credit=Math.max(0,2-sd.filter(c=>c!==a&&c!==b).length);
       cap+=credit;const key=a+","+b;
       check(loads.has(key),"actual pair conflict");
       loads.set(key,loads.get(key)+credit);
     }
     check(cap<=2*raw,"capacity");marks++;capacityChecks++;
   }
   for(const [a,b] of P){
     const d=a*b,q=Math.floor(N/d),C=S.filter(c=>c!==a&&c!==b);
     const correction=C.reduce((s,c)=>s+Math.floor(q/c),0);
     let direct=0;for(let m=d;m<=N;m+=d)direct+=C.filter(c=>m%c===0).length;
     check(direct===correction,"floor correction");
     const credit=loads.get(a+","+b);
     check(credit+correction>=2*q,"half credit lower");
     if(correction>=q)allFloor=false;
     if(mass(C)<D)check(correction<=q-1,"strict floor slack");
     if(correction<q){check(BigInt(credit)*BigInt(d)>=BigInt(N+1),"demand");pairDemands++}
   }
   check(!remainder||allFloor,"remainder implies floor");
   if(allFloor){
     floorBudget++;if(!remainder)floorBeyond++;
     const weight=P.reduce((s,[a,b])=>s+D*D/BigInt(a*b),0n);
     check(BigInt(N+1)*weight<=2n*BigInt(excess)*D*D,"floor global energy");
   }
   if(N===121&&A.join(",")==="2,3,5,7,11"){floorExample.remainder=remainder;floorExample.floor=allFloor;floorExample.excess=excess;floorExample.loads=[...loads];}
   if(remainder){
     remainderBudget++;
     if(!budget)beyond++;
     if(triple)triples++;
     const weight=P.reduce((s,[a,b])=>s+D*D/BigInt(a*b),0n);
     check(BigInt(N+1)*weight<=2n*BigInt(excess)*D*D,"global energy");
   }
   if(budget)smallBudget++;
   families++;
   if(N===30&&A.join(",")==="2,3,5"){example.budget=budget;example.remainder=remainder;example.triple=triple;example.loads=[...loads];example.excess=excess;}
 }
 for(let mask=0;mask<1024;mask++){
   const A=Array.from({length:10},(_,i)=>i+1).filter(a=>mask&(1<<(a-1)));
   for(let N=1;N<=60;N++)test(A,N);
 }
 test([2,3,7,43],1806);test([2,3,5,7,11],2310);test([2,3,5],30);test([2,3,5,7,11],121);
 check(floorExample.remainder===false&&floorExample.floor===true,"strict floor extension");
 check(example.budget===false&&example.remainder===true&&example.triple===true,"strict extension");
 check(pairs([2,8,16]).reduce((s,[a,b])=>s+Math.max(0,2-[2].filter(c=>c!==a&&c!==b).length),0)===5,"noncoprime capacity falsifier");
 check(1*6<9,"strict remainder falsifier: pair (2,3), N=8, A={1,2,3}");
 return {families,smallBudget,remainderBudget,beyond,triples,marks,pairDemands,capacityChecks,floorBudget,floorBeyond,example,floorExample};
}
console.log(JSON.stringify(replay()));
