// Exact Lin–Martelli colour-cover Betti numbers and branch-sign orbit.
const Z=[0,0], O=[1,0], F=[0,1], I=[-1,1], add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b], mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d], sum=v=>v.reduce(add,Z);
const dot=(x,y)=>sum(x.map((a,i)=>mul(a,y[i]))), qmul=(x,y)=>[[1,-2,-3,-4],[2,1,4,-3],[3,-4,1,2],[4,3,-2,1]].map(row=>sum(row.map((k,i)=>mul(x[i],k>0?y[k-1]:neg(y[-k-1])))).map(a=>a/2));
const p=[F,I,O,Z], qs=[[[2,0],Z,Z,Z],[F,O,Z,I],[F,O,Z,neg(I)],[F,Z,I,neg(O)],[F,neg(I),O,Z],[F,Z,I,O],[Z,Z,Z,[2,0]]]; qs.push(...qs.slice(1,6).map(q=>qmul(qs[6],q)));
const coords=[],colors=[],extra=[5,1,4,0,1,0];
for(let i=0;i<12;i++){let q=qs[i];for(let k=0;k<10;k++){let s=1-k%2; coords.push(q); colors.push(1<<(s+(i>=6?2:0)) ^ (extra[i%6]&1?16<<s:0) ^ (extra[i%6]&4?64:0));q=qmul(q,p);}}
const adj=coords.map(q=>new Set(coords.flatMap((r,j)=>String(dot(q,r))==="0,2"?[j]:[])));
const ext=t=>[...adj[t[0]]].filter(j=>j>t.at(-1)&&t.every(i=>adj[i].has(j)));
const vertices=colors.map((_,i)=>[i]), edges=vertices.flatMap(t=>ext(t).map(i=>[...t,i])), tris=edges.flatMap(t=>ext(t).map(i=>[...t,i])), tets=tris.flatMap(t=>ext(t).map(i=>[...t,i]));
const span=a=>{let s=new Set([0]);for(const x of a)for(const y of [...s])s.add(x^y);return s;};
const parity=x=>{let s=0;while(x){s^=1;x&=x-1;}return s;};
const chars=H=>Array.from({length:128},(_,c)=>c).filter(c=>[...H].every(h=>!parity(c&h)));
function comp(V){let s=new Set(V),cc=0;while(s.size){cc++;let v=s.values().next().value;s.delete(v);let q=[v];for(const a of q)for(const b of adj[a])if(s.delete(b))q.push(b);}return cc;}



const check=(x,msg)=>{if(!x)throw Error(msg);};
check([vertices.length,edges.length,tris.length,tets.length].join()==="120,720,1200,600","600-cell counts");
const G=[0,63,64,127];
const seen=new Set(tets.flatMap(t=>[...span(t.map(i=>colors[i]))]));
const free=Array.from({length:127},(_,i)=>i+1).filter(x=>!seen.has(x));
check(free.join()==="15,48,63,127","all free colour involutions");
check(free.every(x=>!parity(x&15)),"free covers oriented");
const weight=c=>comp(vertices.flat().filter(i=>parity(c&colors[i])))-1;
const betti=H=>chars(new Set(H)).filter(c=>c).reduce((s,c)=>s+weight(c),0);
const counts=free.map(h=>betti([0,h]));
check(counts.join()==="15,21,25,23","four b1 numbers");
check(betti([0])===51&&betti(G)===23&&betti([0,15,48,63])===5,"cross checks");
const signs=[27,30,39,45];
const mask=x=>signs.reduce((s,c,i)=>s+(parity(c&x)<<i),0);
const plus=Array.from({length:128},(_,x)=>x).filter(x=>!parity(15&x));
check(new Set(plus.map(mask)).size===8&&plus.every(x=>!parity(mask(x))),"even sign masks for oriented translations");
check(signs.reduce((a,b)=>a^b,0)===15,"sign parity equals ambient orientation");
const kernel=plus.filter(x=>!mask(x));
check(kernel.join()==="0,21,42,63,64,85,106,127","exact orbit stabilizer");
check(signs.every(c=>chars(new Set(G)).includes(c)),"descends to quotient");
check([63,127].every(h=>free.includes(h))&&63==(127^64),"two distinct genuine double covers");
console.log(JSON.stringify({free,counts,orientedSignOrbit:8,orientedSignOrbits:2,kernel},null,2));
