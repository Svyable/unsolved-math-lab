// Exact isolated and mixed residual quotient census. Run with Node.
// Coefficients are exact in Z[φ]; modular elimination uses Z/4 and F₂.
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


const intersection=(a,b)=>[...a].filter(x=>b.has(x));
const vs=Array.from({length:128},(_,i)=>i).filter(x=>!parity(x&15));
const local=tets.map(t=>{
 const c=t.map(i=>colors[i]);
 let tab=Array.from({length:16},(_,s)=>c.reduce((a,x,k)=>a^((s>>k)&1?x:0),0));
 if(new Set(tab).size!==16)throw Error("vertex dependence");
 return tab;
});
const ridge=edges.map(([i,j])=>{
 const e=intersection(adj[i],adj[j]), v=e.flatMap(k=>e.filter(l=>l>k&&adj[k].has(l)).map(l=>[k,l]));
 const C=[colors[i],colors[j]], E=e.map(k=>colors[k]);
 if(e.length!==5||v.length!==5)throw Error("not a pentagon");
 const sign=span([...C,...E.map(x=>128^x)]);
 return {i,j,e,v,C,E,sign,involution:C[0]^C[1],bstab:span(C),estab:E.map(x=>span([...C,x])),vstab:v.map(r=>span([...C,...r.map(k=>colors[k])]))};
});

const ck=(x,m)=>{if(!x)throw Error(m)};
const wt=x=>{let k=0;while(x){k++;x&=x-1n;}return k;};
for (const a of [86,89]) {
 const G=span([63,a]), rep=x=>Math.min(...[...G].map(h=>x^h));
 const labels=Array.from({length:128},(_,i)=>i).filter(i=>rep(i)===i);
 const ed=new Map(), walk=(g,L)=>{
   const row=new Map(),start=g;
   for(const i of L){
     const h=rep(g^colors[i]), key=Math.min(g,h)*120+i;
     ck(g!==h,"facet loop");
     if(!ed.has(key))ed.set(key,ed.size);
     const k=ed.get(key), v=((row.get(k)||0)+(g<h?1:-1))&3;
     if(v)row.set(k,v);else row.delete(k);g=h;
   }
   ck(g===start,"closed loop");return row;
 };
 const piv=new Map(), extra=[];
 const reduce=(row)=>{
   while(true){
      let p=null;
      for(const i of row.keys()){const z=piv.get(i);if(z&&(!p||z.order<p.order))p=z;}
      if(!p)return row;
      const x=row.get(p.col);
      for(const [i,v] of p.row){const w=((row.get(i)||0)-x*v)&3;if(w)row.set(i,w);else row.delete(i);}
   }
 };
 function add(row){
   reduce(row);const col=[...row].find(([,v])=>v&1)?.[0];
   if(col===undefined){extra.push(row);return;}
   const u=row.get(col);
   piv.set(col,{col,order:piv.size,row:new Map([...row].map(([i,v])=>[i,(u*v)&3]))});
 }
 for(const R of ridge)if(!G.has(R.involution))for(const g of repsFor(R))add(walk(g,[R.i,R.j,R.i,R.j]));
 function repsFor(R){const S=[...span([...G,...R.C])];return labels.filter(g=>g===Math.min(...S.map(h=>g^h)));}
 const B=ridge.filter(R=>G.has(R.involution)).map(R=>reduce(walk(0,[R.i,R.j])));
 const E=[];
 for(const T of tets){
   const cols=T.map(i=>colors[i]), all=cols.reduce((x,y)=>x^y,0), S=span([...cols,...G]);
   if(!G.has(all)||[...span(cols)].filter(h=>G.has(h)).length!==2)continue;
   for(const g of labels)if(g===Math.min(...[...S].map(h=>g^h)))E.push(reduce(walk(g,T)));
 }
 ck(B.length===10&&E.length===40,"counts");
 const qPiv=new Map(), code=new Map(), all=[...B,...E];
 function highBit(v){return v.toString(2).length-1;}
 function binaryInsert(T,z){while(z){const k=highBit(z);if(T.has(k))z^=T.get(k);else{T.set(k,z);break;}}}
 for(const row of extra){
   reduce(row); let bits=0n;
   for(const [i,v] of row){ck(v===2,"even residual");bits^=1n<<BigInt(i);}
   binaryInsert(qPiv,bits);
 }
 const free=[...ed.values()].filter(i=>!piv.has(i));
 function emit(fn){
   let word=0n;
   for(const [j,r] of all.entries()){
     let z=0;for(const [i,v] of r)z+=v*fn(i);
     ck(z%2===0,"meridians have order two");
     if(z&2)word|=1n<<BigInt(j);
   }
   binaryInsert(code,word);
 }
 for(const k of free)emit(i=>i===k?2:0);
 for(const k of free)if(!qPiv.has(k)){
    let v=1n<<BigInt(k);
    for(const [i,r] of [...qPiv].sort((a,b)=>a[0]-b[0]))if(wt(v&r)%2)v|=1n<<BigInt(i);
    emit(i=>Number((v>>BigInt(i))&1n));
 }
 const basis=[...code.values()], w=basis.map(z=>wt(z>>10n));
 const odd=basis.flatMap((x,i)=>basis.slice(i+1).filter(y=>wt((x&y)>>10n)%2).map(y=>[String(x),String(y)]));
 ck(ed.size===1920 && piv.size===1773 && qPiv.size===103,"mod-4 Smith certificate");
 ck(code.size===20 && w.every(x=>x%4===0) && odd.length===0,"doubly-even exceptional projection");
 console.log(JSON.stringify({a,units:piv.size,twos:qPiv.size,dim:code.size,weights:w,odd}));
}
