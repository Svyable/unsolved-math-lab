
// Doubled coordinates for exact centered intervals; all lengths are integers.
const ck=(q,t)=>{if(!q)throw Error(t);};
const overlap=(a,b,c,d)=>Math.max(0,Math.min(b,d)-Math.max(a,c));
let brackets=0,empty=0;
for(let mask=1;mask<1<<10;mask++){
 const S=Array.from({length:10},(_,i)=>2*i).filter((_,i)=>mask>>i&1);
 for(let a=0;a<=18;a++)for(let b=a;b<=18;b++)for(let eta=1;eta<=4;eta++)
  for(let r=eta;r<=2*eta;r++){
   const mass=S.filter(x=>a<=x&&x<=b).length;
   const A=S.reduce((n,x)=>n+overlap(x-r,x+r,a-2*eta,b+2*eta),0);
   const B=S.reduce((n,x)=>n+overlap(x-r,x+r,a+2*eta,b-2*eta),0);
   ck(B<=2*r*mass&&2*r*mass<=A,"centered-window mass bracket");brackets++;
   if(!mass&&b-a>=2*r){
    const C=S.reduce((n,x)=>n+overlap(x-r,x+r,a+r,b-r),0);
    ck(C===0,"all centered windows of contained void empty");empty++;
   }
  }
}
ck(2048n*(4n**4n-2n**4n)===15n*8n**4n*8n,"empty interval constant");
ck(4n*(2n**3n-1n)===28n && 2n*(2n**2n-1n)===6n,"radius integrals");
console.log({brackets,empty});
