// Check the exact translate-energy inequality after deleting arbitrary blocks.
const n=10;
let cases=0;
function differences(xs){
 const out=new Set();
 for(let j=0;j<xs.length;j++)for(let i=0;i<j;i++){
  const d=xs[j]-xs[i]; if(out.has(d))return null; out.add(d);
 }
 return out;
}
for(let m=0;m<2**n;m++){
 const A=Array.from({length:n},(_,i)=>i).filter(i=>m&(1<<i));
 if(!differences(A))continue;
 for(let cut=1;cut<5;cut++)for(let h=1;h<14;h++){
  const L=A.filter(i=>i<cut), R=A.filter(i=>i>=n-cut);
  const B=A.filter(i=>i>=cut&&i<n-cut), k=B.length;
  const F=new Set([...differences(L),...differences(R)]);
  for(const p of L.concat(R))for(const q of B)F.add(Math.abs(p-q));
  const W=[...F].reduce((z,d)=>z+Math.max(0,h-d),0);
  const len=n-2*cut;
  if(k*k*h*h>(len+h-1)*(h*h+(k-1)*h-2*W))throw Error("budget");
  cases++;
 }
}
console.log({cases});