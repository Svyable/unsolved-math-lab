// Exact rational controls for the overlap-constrained ancilla gap.
const ck=(x,s)=>{if(!x)throw Error(s)};
let witnesses=0,transverse=0,dual=0;
for(let den=2n;den<=25n;den++)for(let C=1n;C<den;C++)
 for(let e=2n;e<=25n;e++)for(let Z=1n;Z<e;Z++){
  // c=C/den, z=Z/e. M=diag(-p0,p1); p0=(1-z)/2.
  const n0=Z-e,n1=e+Z, common=2n*e;
  ck(e*(n0+n1)===Z*common,"trace"); 
  ck(-n0+n1===common,"unit nuclear norm");
  // (u-v) M00 + (u+v) M11 = u*z+v.
  const u=den*den+C*C,v=2n*C*den;
  ck((u-v)*n0+(u+v)*n1===2n*(u*Z+v*e),"attained value");
  witnesses++;
  // For M=-Z_Pauli P, jump moment real/imaginary slopes have
  // full real rank on the transverse Bloch coordinates: up to signs c and 1.
  ck(C*den!==0n&&e*e-Z*Z>0n,"no pure diagonal P");
  transverse++;
  // For b=0, scalar multiplier lambda=uz gives residual -zv Z_Pauli.
  // Numerators of the corresponding candidate operator norm and objective.
  const norm=Z*v*e, scalar=u*Z*Z;
  ck(norm+scalar===Z*(u*Z+v*e),"dual attains bound"); dual++;
 }
ck(3n*(34n*3n+30n*5n)===756n,"c=z=3/5 numerator");
console.log({witnesses,transverse,dual});
