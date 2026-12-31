import assert from 'node:assert/strict';
// t=v², u=z². In integer units use v=i/N, z=j/N; cross multiply.
// -(C/2) z² + K v z <= K² v²/(2C).
let checks=0;
const N=43n;
for(let C=1n;C<=9n;C++)for(let K=0n;K<=12n;K++){
 for(let i=0n;i<=N;i++)for(let j=0n;j<=N;j++){
  const gap=K*K*i*i-2n*C*K*i*j+C*C*j*j;
  assert.equal(gap,(K*i-C*j)**2n);
  assert(gap>=0n);
  // Localization estimate K*v*z <= (C/4) z² + (K²/C)v².
  assert(4n*K*K*i*i-4n*C*K*i*j+C*C*j*j>=0n);
  checks+=3;
 }
}
console.log(`${checks} exact integer budget checks`);
