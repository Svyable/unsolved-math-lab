// Exact arithmetic for L=a[k+2r(1+a)^2] and its moment bound.
let checked=0, test=0;
for (let k=2n;k<=50n;k++) for(let d=2n;d<=85n;d++) {
  for(let n=1n;n*(k-1n)<d;n++) for(let p=1n;p<=23n;p++) {
    const q=7n; // a=n/d, r=p/q. Monotonicity: 0<a<1/(k-1).
    const den=q*d**3n;
    const L=k*n*q*d*d+2n*p*n*(d+n)**2n;
    // 2r*m=(qd-n*((k-1)q+2p))/(qd).
    const rm=(q*d-n*((k-1n)*q+2n*p))*d*d;
    const rhs=den+q*n*d*d+2n*p*(2n*n*n*d+n**3n)-rm;
    if(L!==rhs) throw Error('IBP identity');
    checked++;
    if(rm<6n*p*n*n*d) continue; // m>=3a^2
    const bound=den+q*n*d*d-2n*p*n*n*(d-n);
    if(L>bound || (k-1n)*bound>=k*den) throw Error('sign');
    test++;
  }
}
console.log({identityCases:checked,signCases:test});
