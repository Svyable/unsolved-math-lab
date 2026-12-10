const ck=(x,m)=>{if(!x)throw Error(m)};
let sets=0,allDouble=0,triples=0,quads=0,crosses=0;
for(let v=3;v<=19;v+=2)for(let mask=1;mask<1<<v;mask++){
 const A=[];for(let k=0;k<v;k++)if(mask>>k&1)A.push(k);
 const D=new Map();let ok=true;
 for(let i=0;i<A.length&&ok;i++)for(let j=i+1;j<A.length;j++){
  const d=A[j]-A[i];if(D.has(d)){ok=false;break}
  D.set(d,[A[i],A[j]])
 }
 if(!ok)continue;sets++;
 const P=new Map();for(const [d,e] of D)if(2*d<v&&D.has(v-d))P.set(d,[e,D.get(v-d)]);
 let t=0,Q=new Map(),paired=new Map();
 for(const [d,E] of P){
  const V=[...new Set(E.flat())].sort((a,b)=>a-b);
  if(V.length===3){t++;continue}
  ck(V.length===4,"three or four points");
  const [l,a,b,r]=V;
  ck((r-l)+(b-a)===v,"two admissible pairings");
  const k=Math.min(r-l,b-a), j=Math.min(b-l,r-a);
  ck(P.has(k)&&P.has(j)&&k!==j,"distinct complementary class");
  ck(d===k||d===j,"involution domain");
  const peer=d===k?j:k;
  ck(!paired.has(peer),"no two classes charge one peer");
  paired.set(peer,d);
  const key=V.join(",");Q.set(key,1+(Q.get(key)??0));
  if(d===k&&Math.min(b-l,r-a)>d)crosses++;
 }
 ck([...Q.values()].every(x=>x===2),"exact multiplicity");
 ck(P.size===t+2*Q.size,"three/four partition");
 allDouble+=P.size;triples+=t;quads+=Q.size;
}
console.log({sets,allDouble,triples,quads,crosses});
