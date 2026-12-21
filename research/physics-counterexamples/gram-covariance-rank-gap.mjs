// Exact sign and normalization checks for the rank-gap formula.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const f=(a,b=1n)=>{if(b<=0n)throw Error('bad denominator');const g=gcd(a,b);return[a/g,b/g]};
const add=([a,b],[c,d])=>f(a*d+b*c,b*d);
const mul=([a,b],[c,d])=>f(a*c,b*d);
const div=([a,b],[c,d])=>f(a*d,b*c);
const eq=([a,b],[c,d])=>a===c&&b===d;
const lt=([a,b],[c,d])=>a*d<c*b;
let n=0;
for(let d=3n;d<=32n;d++) for(let b=2n;b<=40n;b++) for(let a=-b+1n;a<b;a++){
 if(a===0n || b+(d-1n)*a<=0n)continue;
 const c=f(a,b), gp=f(b+(d-1n)*a,b), gm=f(b-a,b), G=lt(gp,gm)?gm:gp;
 const k=d-1n;
 const C=div(mul(c,c),f(4n*d)), amp=add(div(f(1n),gp),div(f(1n),mul(f(k),gm)));
 const q0=mul(C,amp), m=div(C,G), gamma=div(m,q0);
 if(!eq(gamma,div(f(1n),mul(G,amp))))throw Error('gamma');
 for(let r=1n;r<k;r++){
   const loss=f(k-r,r*k);
   const squared=div(f(1n),add(f(1n),mul(gamma,loss)));
   if(!lt(squared,f(1n))||!lt(f(0n),squared))throw Error('gap');
   if(d===3n&&2n*a===b&&!eq(squared,f(6n,7n)))throw Error('rank 1, d=3');
   n++;
 }
}
console.log(n+' exact rank-gap checks');
