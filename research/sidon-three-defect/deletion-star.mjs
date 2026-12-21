// Exact replay of the prescribed deletion star. Run with Node.js.
function check(b,msg){if(!b)throw Error(msg)}
function sums(a,b,same=false){
 const H=new Map();
 for(let i=0;i<a.length;i++)for(let j=same?i:0;j<b.length;j++){
  const s=a[i]+b[j], l=H.get(s)??[]; l.push([a[i],b[j]]);H.set(s,l);
 }
 return H;
}
let cases=0,controls=0;
for(let r=0;r<=64;r++){
 const p=Array.from({length:2*r},(_,i)=>5n**BigInt(i));
 const L=5n**BigInt(2*r), m=p.map(t=>L+t), E=[];
 for(let i=0;i<r;i++)E.push(m[2*i]+m[2*i+1]);
 const M=[0n,...m], U=[...M,...E];
 check(E.every(e=>m.every(x=>x<e)),"outside span");
 for(const S of [M,E])check([...sums(S,S,true).values()].every(x=>x.length===1),"individual Sidon");
 check([...sums(E,M).values()].every(x=>x.length===1),"cross-sum injection");
 const conflicts=[...sums(U,U,true)].filter(([,l])=>l.length>1);
 check(conflicts.length===r,"exact number of conflicts");
 for(const [s,l] of conflicts){
   const i=E.indexOf(s); check(i>=0&&l.length===2,"no accidental repetition");
   check(l.some(([a,b])=>a===0n&&b===s),"anchor");
   check(l.some(([a,b])=>a===m[2*i]&&b===m[2*i+1]),"designated pair");
 }
 check([...sums(U.slice(1),U.slice(1),true).values()].every(l=>l.length===1),"delete the anchor");
 // If the anchor stays, different conflicts need different deletions.
 // Delete the first vertex of every designated pair to see r is sufficient.
 const retain=U.filter(x=>!m.some((y,j)=>j%2===0&&x===y));
 check([...sums(retain,retain,true).values()].every(l=>l.length===1),"retain anchor using r deletions");
 cases++; controls+=conflicts.length;
}
console.log({cases,checkedConflicts:controls});
