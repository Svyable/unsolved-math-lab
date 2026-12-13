// Exact arithmetic for the numerical inequalities in the repeated-largest-atom exclusion.
let dust=0, zero=0, two=0;
for(let D=5n;D<=50n;D++) {
  for(let J=(D+4n)/5n;J<=D;J++){
    if(25n*(-J*J+6n*J*D-D*D)<4n*D*D)throw Error("k=2");
    two++;
  }
  for(let Y=1n;Y<D;Y++) for(let k=3n;k<=100n;k++){
    const H=(k-1n)*D, num=H+D-Y;
    if(Y*num*num>D*H*H ||k+7n>2n*(k+2n))throw Error("k>=3");
    zero++;
  }
  for(let A=1n;A<D;A++)for(let J=0n;J<=A;J++){
    if((D+A)*D+(D-A)*J>=2n*D*D)throw Error("dust");
    dust++;
  }
}
console.log({dust,zero,two});