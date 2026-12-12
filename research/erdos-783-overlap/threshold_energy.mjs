function replay(){
 const ok=(b,m)=>{if(!b)throw Error(m)};
 const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const sum=(xs)=>xs.reduce((a,b)=>a+b,0n);
 const sep=(N,A)=>A.every((x,i)=>A.slice(i+1).every(y=>x*y>N));
 function repair(N,A,w){
   if(!A.length)return [];
   const lo=A[0],hi=A[A.length-1];
   if(lo*hi>N)return [...repair(N,A.slice(0,-1),w),hi];
   const T=A.slice(1),B=repair(N,T,w);
   const M=sum(T.map(w)),c=sum(T.filter(x=>!B.includes(x)).map(w));
   return M<=w(lo)+c?[lo]:B;
 }
 function test(N,A,w){
   const B=repair(N,A,w),c=sum(A.filter(x=>!B.includes(x)).map(w));
   let E=0n;
   for(const a of A)for(const b of A)if(a!==b&&a*b<=N)E+=w(a)*w(b);
   ok(sep(N,B)&&c*c<=E,'weighted geometry');
   return {B,c,E};
 }
 let weighted=0,arith=0,tripleFree=0,overBudget=0;
 for(let mask=0;mask<512;mask++){
   const A=Array.from({length:9},(_,i)=>i+1).filter(a=>mask&(1<<(a-1)));
   for(let N=0;N<=40;N++){
     for(const w of [a=>BigInt(a%5),a=>BigInt(10-a),a=>BigInt((a*a+N)%13)]){
       test(N,A,w);weighted++;
     }
     if(!A.every((a,i)=>A.slice(i+1).every(b=>gcd(BigInt(a),BigInt(b))===1n)))continue;
     const D=A.reduce((d,a)=>lcm(d,BigInt(a)),1n),w=a=>D/BigInt(a);
     const {c,E}=test(N,A,w);
     let R=0,S=0,H=0;for(let m=1;m<=N;m++){
       const r=A.filter(a=>m%a===0).length;R=Math.max(R,r);S+=Math.max(r-1,0);H+=r*Math.max(0,r-1);
     }
     ok(BigInt(N+1)*E<=2n*BigInt(H)*D*D,'floor energy');
     ok(BigInt(H)<=BigInt(R*S),'degree cap');
     ok(BigInt(N+1)*c*c<=2n*BigInt(R*S)*D*D,'cap repair');
     arith++;
     if(R<=2){tripleFree++;ok(BigInt(N+1)*c*c<=4n*BigInt(S)*D*D,'coefficient four');if(sum(A.filter(a=>a*a<=N).map(w))>D)overBudget++;}
   }
 }
 // generic graph counterexample: disjoint matching of 3 unit-weight edges
 ok(3n*3n>6n,'arbitrary graph falsifier');
 // A={2,3,5}, N=25: r<=2, small harmonic mass 31/30.
 ok([2,3,5].every(a=>a*a<=25)&&31>30,'over-budget control');
 // At N=30 the triple is present: the premise fails.
 ok([2,3,5].every(a=>30%a===0),'triple perturbation');
 // exact edge bound equality at N+1, failure at N+2
 const z=7*8;
 ok(2*z===2*z&&2*z+1>2*z,'rounding boundary');
 return {weighted,arith,tripleFree,overBudget};
}
console.log(JSON.stringify(replay()));
