import assert from 'node:assert/strict';
let checks=0;
for(let d=2n;d<=55n;d++) for(let b=2n;b<=95n;b++) for(let a=-4n;a<=8n;a++){
 if(a===0n)continue;
 const gp=b+(d-1n)*a, gm=b-a;
 if(gp<=0n||gm<=0n)continue;
 // Check trace and norm simplifications in common rational denominators.
 assert.equal(b*gm+(d-1n)*b*gp-gp*gm,(d-1n)*(b*b+(d-2n)*a*b+a*a));
 assert.equal((d-1n)**2n*b*gm+(d-1n)*b*gp,d*(d-1n)*b*b);
 checks+=2;
}
for(let b=2n;b<=300n;b++)for(let a=1n;a<b;a++){
 assert.equal((b+a)**2n-8n*a*(b-a),(3n*a-b)**2n);
 assert.equal(b*b-4n*a*(b-a),(2n*a-b)**2n);
 checks+=2;
}
console.log(`${checks} exact Gram and optimum identities`);
