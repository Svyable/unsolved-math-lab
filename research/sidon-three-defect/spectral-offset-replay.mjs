// Exact integrated-CDF identity on the grid {0,1/q,...,(q-1)/q}.
const check=b=>{if(!b)throw Error("identity");};
let pairs=0,rotations=0;
for(let q=2;q<=29;q++){
 const normNumer=q*(q*q-1); // denominator 6 q^4 after integrating phase probabilities and centering
 function verify(rows){
   check(rows.length===q*q);
   let D=0,C=0;
   for(const [x,y] of rows){
     pairs++;
     D+=Math.abs(x-y);
     for(let j=0;j<q;j++)C+=(q*Number(x<=j)-j-1)*(q*Number(y<=j)-j-1);
   }
   // D/q^3 is the mean absolute distance and C/q^5 the covariance integral.
   check(2*C===q*q*(normNumer/3-D));
   return C;
 }
 // q(q^2-1)/3 is always integral.
 const iid=Array.from({length:q*q},(_,i)=>[Math.floor(i/q),i%q]);
 check(verify(iid)===0);
 for(let k=0;k<q;k++){
   const phase=Array.from({length:q*q},(_,i)=>[i%q,(i%q+k)%q]);
   const c=verify(phase);rotations++;
   if(k===0)check(c>0);
 }
}
console.log(JSON.stringify({pairs,rotations}));
