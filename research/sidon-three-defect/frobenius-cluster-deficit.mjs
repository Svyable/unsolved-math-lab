// Exact fixed-characteristic Singer multiplier dissection.
const ck=(b,m)=>{if(!b)throw Error(m)};
function fixture(e,poly){
 const q=2**e,v=q*q+q+1, n=q**3-1, exp=[1], seen=new Set(exp);
 for(let j=1;j<n;j++){
  let x=exp[j-1]*2;if(x>n)x^=poly;
  ck(!seen.has(x),"primitive generator");exp.push(x);seen.add(x);
 }
 const D=Array.from({length:v},(_,x)=>x).filter(x=>(exp[x]^exp[x*q%n]^exp[x*q*q%n])===0);
 ck(D.length===q+1,"size");
 const S=new Set(D), dif=new Set();
 for(let a of D){ck(S.has(2*a%v),"Frobenius");for(let b of D)if(a!==b)dif.add((a-b+v)%v)}
 ck(dif.size===v-1,"perfect differences");return {q,v,D};
}
let overlap=0,packing=0,controls=0;
for(const [e,p] of [[1,0xb],[2,0x43],[3,0x211],[4,0x1053]]){
 const {q,v,D}=fixture(e,p);
 for(const u of [1,2,v-1])for(const z of [0,1,v-1]){
  const E=D.map(a=>(u*a+z)%v), S=new Set(E);
  for(let start=0;start<v;start++)for(let s=0;s<=Math.min(q,Math.floor((v-1)/3));s++){
   const C=E.filter(x=>(x-start+v)%v<=s);
   for(const t of [2,4])for(const J of [2,3]){
    if((t**(J-1)+1)*s>=v||t**(J-1)*s+1>=v)continue;
    const G=Array.from({length:J},(_,i)=>C.map(a=>(t**i*(a-z+v)+z)%v));
    ck(G.flat().every(a=>S.has(a)),"affine invariance");
    for(let i=0;i<J;i++)for(let j=0;j<i;j++){
     const r=G[i].filter(a=>G[j].includes(a)).length;
     ck(r*(r-1)*t**(i-j)<=2*s,"short inverse strip");overlap++;
    }
    const seen=new Set(), dis=[];
    for(const g of G){dis.push(g.filter(a=>!seen.has(a)).length);g.forEach(a=>seen.add(a))}
    const H=t**(J-1)*s+1,n=seen.size;
    let left=0;for(let i=0;i<J;i++)left+=dis[i]**2*(H-t**i*s);
    // Multiply the centered window budget by v.
    ck(left*v<=q*H*(v-H)+(2*n*(q+1)-n*n)*H*H,"disjoint centered packing");
    packing++; if(C.length>1)controls++;
   }
  }
 }
}
console.log({overlap,packing,controls});
