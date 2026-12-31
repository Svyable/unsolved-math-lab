const assert=(x)=>{if(!x)throw Error("certificate failed")};
function sidon(a){const d=new Set();for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){const x=a[i]-a[j];if(d.has(x))return false;d.add(x)}return true}
function edges(a){const ts=[];for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++){const k=a.indexOf(a[i]+a[j]);if(k>=0)ts.push([...new Set([i,j,k])])}return ts}
function forest(ts){
 const adj=ts.map(()=>[]);for(let i=0;i<ts.length;i++)for(let j=0;j<i;j++)if(ts[i].some(x=>ts[j].includes(x))){adj[i].push(j);adj[j].push(i)}
 const seen=new Set();
 const dp=(x,p)=>{assert(!seen.has(x)&&adj[x].length<=3);seen.add(x);
 const cs=adj[x].filter(v=>v!==p).map(v=>dp(v,x));const base=cs.reduce((s,c)=>s+c[1],0);
 return [base,base+Math.max(0,...cs.map(([a,b])=>1+a-b))]};
 let m=0;for(let i=0;i<ts.length;i++)if(!seen.has(i))m+=dp(i,-1)[1];return m
}
let pools=0,completions=0;
for(let z=0;z<1<<14;z++){
 const a=Array.from({length:14},(_,i)=>BigInt(i+1)).filter((_,i)=>z&(1<<i));if(!sidon(a))continue;
 const ts=edges(a);let best=0;
 for(let mask=0;mask<1<<a.length;mask++){
  const b=a.filter((_,i)=>mask&(1<<i));const good=sidon([0n,...b]);assert(good===ts.every(t=>!t.every(i=>mask&(1<<i))));if(good)best=Math.max(best,b.length);completions++;
 }
 assert(best===a.length-ts.length+forest(ts));
 assert(2*best>=a.length);if(ts.every(t=>t.length===3))assert(3*best>=2*a.length);pools++;
}
for(let t=1;t<=80;t++){
 const triples=[],doubles=[];
 for(let i=0;i<t;i++){const x=3n**BigInt(2*i),y=3n*x,z=5n**BigInt(i);triples.push(x,y,x+y);doubles.push(z,2n*z)}
 assert(sidon(triples)&&sidon(doubles));
 for(const [a,k] of [[triples,3],[doubles,2]]){
   const ts=edges(a);assert(ts.length===t&&ts.every(e=>e.length===k)&&forest(ts)===0);
 }
}
const linked=edges([1n,3n,4n,9n,13n]);assert(linked.length===2&&forest(linked)===1);
console.log({pools,completions,sharpFixtures:160,linkedFixture:1});
