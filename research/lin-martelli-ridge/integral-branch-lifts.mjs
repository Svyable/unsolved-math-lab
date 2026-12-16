import {span, parity, ridge, G, colors, adj, data, target, flows, check} from "./branch-adjunction-characters.mjs";

// Solve lift congruences directly on physical chamber-orbit cells, without inverting 2.
const representative=(g,S)=>Math.min(...[...S].map(h=>g^h));
const reps=S=>Array.from({length:128},(_,i)=>i).filter(i=>representative(i,S)===i);
const ridgeIds=new Map(), eqs=[];
for(const R of ridge){
 const B=span([...G,...R.C]), ids=new Map();
 for(const g of reps(B))ids.set(g,ridgeIds.size*128+g);
 ridgeIds.set(R.i*120+R.j,{ids,B});
}
for(let i=0;i<120;i++){
 const S=span([...G,colors[i]]);
 for(const g of reps(S)){
  const row=new Map();
  for(const j of adj[i]){
   const {ids,B}=ridgeIds.get(Math.min(i,j)*120+Math.max(i,j));
   row.set(ids.get(representative(g,B)), j>i?1:-1);
  }
  eqs.push({row,rhs:0});
 }
}
const equations=(signs)=>{
 const rows=[...eqs];
 for(const d of data){
  const {R,key}=d,{ids,B}=ridgeIds.get(key);
  const D=span([...B,...R.E]);
  const side=reps(B).filter(g=>D.has(g));
  const c=d.ori[0], rhs0=d.N/4; // magnitude 2g-2
  const a=target(d), f=flows.get(a).get(key), q=signs.get(a)*f;
  for(const g of reps(D)){
   const row=new Map(side.map(h=>[ids.get(representative(g^h,B)), parity(c&h)?-1:1]));
   const rhs=rhs0*q*(parity(a&g)?-1:1);
   rows.push({row,rhs});
  }
 }
 return rows;
};

function test(M,input){
 const out=[];
 let A=input;
 while(M>1){
  const norm=x=>x&(M-1);
  const piv=new Map(), extra=[];
  function reduce(row,rhs){
   while(true){
    let q=null;
    for(const col of row.keys()){
      const cur=piv.get(col);if(cur&&(!q||cur.k<q.k))q=cur;
    }
    if(!q)return rhs;
    const x=row.get(q.col);
    for(const [i,y] of q.row){
     const t=norm((row.get(i)||0)-x*y);
     if(t)row.set(i,t);else row.delete(i);
    }
    rhs=norm(rhs-x*q.rhs);
   }
  }
  for(let {row,rhs} of A){
    row=new Map([...row].map(([i,x])=>[i,norm(x)]).filter(([,x])=>x));
    rhs=reduce(row,norm(rhs));
    const col=[...row.keys()].find(i=>row.get(i)&1);
    if(col===undefined){extra.push({row,rhs});continue;}
    const a=row.get(col);
    let inv=1;while(norm(inv*a)!==1)inv+=2;
    piv.set(col,{k:piv.size,col,row:new Map([...row].map(([i,x])=>[i,norm(x*inv)])),rhs:norm(rhs*inv)});
  }
  A=[];let bad=0;
  for(const {row,rhs:old} of extra){
    const rhs=reduce(row,old);
    if([...row.values()].some(x=>x&1))throw Error("even sanity");
    if((rhs&1)||(!row.size&&rhs))bad++;
    if(row.size) A.push({row:new Map([...row].map(([i,x])=>[i,x/2])),rhs:rhs>>1});
  }
  out.push({M,rank:piv.size,bad,left:A.length});
  if(bad)return out;
  M/=2;
 }
 return out;
}
const active=[...flows.keys()];
const signSet=new Set(Array.from({length:128},(_,g)=>active.map(c=>parity(c&g)).join("")));
check(signSet.size===16,"translations realize every sign");
const pos=new Map(active.map(c=>[c,1]));

const fullRows=equations(pos);
const physicalCols=[...ridgeIds.values()].reduce((s,b)=>s+b.ids.size,0);
check(eqs.length===1920&&physicalCols===6240&&fullRows.length===2020,"physical cell sizes");
// Check the denominator-8 rational witness directly on the physical cells.
// On unnormalized coordinates U=8*(half-value cocycle).
const evalInt=(row)=>[...row].reduce((s,[id,coeff])=>{
 const R=ridge[Math.floor(id/128)], key=R.i*120+R.j;
 return s+coeff*active.reduce((sum,c)=>sum+(flows.get(c).get(key)||0)*(parity(c&(id%128))?-1:1),0);
},0);
for(const {row,rhs} of fullRows)check(evalInt(row)===4*rhs,"denominator-eight witness");
function assertStages(k,rows,ranks){
 const stages=test(8,rows);
 check(stages.length===3&&stages.every((s,i)=>s.bad===0&&s.rank===ranks[i]),"Smith stages "+k);
 console.log(JSON.stringify({k,stages}));
}
assertStages("coboundary",eqs,[1832,34,0]);
assertStages("half-adjunction lift",fullRows.map(({row,rhs})=>({row,rhs:rhs/2})),[1852,38,0]);
