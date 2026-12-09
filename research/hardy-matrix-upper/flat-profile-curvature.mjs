import assert from 'node:assert/strict';
let checks=0;
for(let k=2n;k<=100n;k++)for(let q=1n;q<=55n;q++)for(let p=0n;p<=60n;p++){
 const num=p*(k-1n)-q*k;
 // Scaled formulas from the two independent curvature calculations.
 const split=p*(k+2n)-(q*k+3n*p);
 const dust=q*k-p*(k-1n);
 assert.equal(split,num);assert.equal(dust,-num);checks+=2;
 if(p===2n*q) {assert.equal(num,q*(k-2n));checks++;}
}
// Algebraic combination of the two integration-by-parts identities.
// r=R/D, a=A/D. Compare 2r(3a²-Ev⁴) with the direct expression.
for(let k=2n;k<=12n;k++)for(let R=1n;R<=18n;R++)for(let A=1n;A<=18n;A++){
 const D=19n;
 const viaMoment=6n*R*A*A-D**3n+((k-1n)*D+2n*R)*A*D;
 // Avoid an intermediate division in the direct expression.
 const directExact=A*(k+2n)*D*D-(D+3n*A)*(D*D-2n*R*A);
 assert.equal(viaMoment,directExact);checks++;
}
console.log(`${checks} exact curvature identities`);
