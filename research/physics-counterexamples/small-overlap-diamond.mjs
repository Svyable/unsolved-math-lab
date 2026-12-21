const z=(x,y=0)=>[x,y], add=([x,y],[u,v])=>[x+u,y+v], m=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
const Z0=z(0), one=z(1), two=z(2), ip=z(0,1), im=z(0,-1);
const I=[[one,Z0],[Z0,one]], X=[[Z0,one],[one,Z0]], Y=[[Z0,im],[ip,Z0]], Z=[[one,Z0],[Z0,z(-1)]];
const mix=(a,b)=>a.map((row,i)=>row.map((v,j)=>add(v,b[i][j])));
const sc=(a,c)=>a.map(row=>row.map(x=>m(x,c)));
const mul=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((sum,x,i)=>add(sum,m(x,b[i][j])),Z0)));
const check=(ok,name)=>{if(!ok)throw Error(name);};
for(const B of [I,X,Y,Z]){
 const l=mix(sc(mix(mul(mul(Y,B),X),sc(mul(mul(X,B),Y),z(-1))),ip),mix(mul(Z,B),mul(B,Z)));
 const r=sc(Z,m(two,add(B[0][0],B[1][1])));
 check(JSON.stringify(l)===JSON.stringify(r),"Pauli cross term");
}
let n=0;
for(let d=2n;d<=101n;d++)for(let p=1n;p<d;p++){
 // c=p/d. In the common denominator p² d²(d²-p²), the squared lower
 // and upper bounds have numerators 4(p+d)^4 and 4(p+d)^4+4p²d².
 const g=4n*(p+d)**4n,h=4n*p*p*d*d;
 check(g>0n&&h>0n&&16n*h<=g,"relative squared upper bound");
 // Squared budget costs, denominators cleared, for κ,h_x,h_y,h_z ∈ {0,..,4}.
 for(let k=0n;k<=4n;k++)for(let hx=0n;hx<=4n;hx++){
  const v=k*k*(d*d-p*p)+hx*hx*d*d;
  check(v>=(k*k+hx*hx)*(d*d-p*p),"combined budget");
 }
 n++;
}
console.log({pauliChecks:4,overlaps:n,budgetChecks:n*25});
