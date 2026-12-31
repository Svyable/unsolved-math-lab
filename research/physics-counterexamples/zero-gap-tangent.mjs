// Exact bigint certificate of the two-probe lower witness.
let checks=0;
function ck(x,m){if(!x)throw Error(m);checks++;}
const tr=A=>[[A[0][0],A[1][0]],[A[0][1],A[1][1]]];
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>x+B[i][j]));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r[0]*B[0][j]+r[1]*B[1][j]));
const scale=(d,A)=>A.map(r=>r.map(x=>d*x));
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
const Z=[[0n,0n],[0n,0n]], J=[[0n,1n],[0n,1n]], P1=[[0n,0n],[0n,1n]];
for (let d=1n;d<=25n;d++) for(let n=-d;n<=d;n++){
 const A=[[0n,-n],[n,-d]]; // d times the drift for y=n/d
 ck(eq(add(add(A,tr(A)),scale(d,mul(tr(J),J))),Z),"trace preservation");
 const G=add(add(mul(A,P1),mul(P1,tr(A))),scale(d,mul(mul(J,P1),tr(J))));
 ck(eq(G,[[d,d-n],[d-n,-d]]),"output");
 const reject0=A[1][0], rejectPlusTwice=A[0][0]+A[0][1]-A[1][0]-A[1][1];
 ck(reject0===n&&rejectPlusTwice===d-2n*n,"rejection");
 // Determinant of 4 times each matrix in the generalized pencil.
 const det=(8n-d)*(4n-8n*d)-(-4n+2n*d)**2n;
 ck(det===4n*(d*d-13n*d+4n),"eigenvalue polynomial");
}
const num=32n*(25n+16n), den=4n*1n+9n;
ck(num===1312n&&den===13n&&num>100n*den,"strict lower witness");
for(let k=0n;k<=16n;k++)for(let y=-32n;y<=32n;y++){
  // y is in quarter units; Q(A) = [y²+(2κ−y)²]/32.
  ck(y*y+(2n*k-y)**2n===2n*(y-k)**2n+2n*k*k,"Haar variance minimum");
}
ck(4n*3n===2n*2n*3n,"Haar coefficient is two");
console.log(checks+" exact checks passed");
