// QN-17: integer replay of two exact linear decoder censuses.
const req=(b,m)=>{if(!b)throw Error(m)};
const P="IXZY", enc=s=>Array.from(s,c=>P.indexOf(c));
const plus=(a,b)=>a.map((x,i)=>x^b[i]);
const w=a=>a.filter(Boolean).length;
const sym=(a,b)=>a.reduce((p,x,i)=>p^+(x!==0&&b[i]!==0&&x!==b[i]),0);
const bins=(e,g)=>g.reduce((p,x,i)=>p|(sym(e,x)<<i),0);
const all=Array.from({length:1024},(_,j)=>Array.from({length:5},(_,i)=>j>>(2*i)&3));
const specs=[
 [["ZIYIZ","IXIYI","XIXII","IZXXX"],["IIXYY","XIXYZ"],2,104,72,["223","234","333","344"]],
 [["XZZXI","IXZZX","XIXZZ","ZXIXZ"],["XXXXX","ZZZZZ"],3,70,70,["333"]]
];
for(const [gg,ll,d,expected,commonExpected,profiles] of specs){
 const gs=gg.map(enc),[a,b]=ll.map(enc);
 const stab=Array.from({length:16},(_,j)=>gs.reduce((v,g,i)=>j>>i&1?plus(v,g):v,[0,0,0,0,0]));
 req(new Set(stab.map(x=>x.join(""))).size===16,"rank");
 req(gs.every(g=>[...gs,a,b].every(h=>!sym(g,h)))&&sym(a,b),"logical basis");
 req(Math.min(...all.filter(e=>!bins(e,gs)&&bins(e,[a,b])).map(w))===d,"distance");
 const pairs=stab.flatMap(g=>stab.map(h=>{
   const x=plus(a,g),z=plus(b,h),xz=plus(x,z);
   return {ws:[w(x),w(z),w(xz)].sort((i,j)=>i-j),common:x.some((u,k)=>!u&&!z[k])};
 })).filter(({ws})=>ws[2]<5);
 req(pairs.length===expected&&pairs.filter(x=>x.common).length===commonExpected,"pair counts");
 req(JSON.stringify([...new Set(pairs.map(x=>x.ws.join("")))].sort())===JSON.stringify(profiles),"weight profiles");
}
const gs=specs[0][0].map(enc),[a,b]=specs[0][1].map(enc),z=plus(b,gs[2]);
const dec=[0,0,0,0,2,2,1,2,1,1,0,0,3,3,1,2];
const chosen=e=>bins(e,[a,b])===dec[bins(e,gs)];
req(dec[1]^dec[2]^dec[3] || dec.some((v,s)=>v!==gs.reduce((q,_,i)=>q^(s>>i&1?dec[1<<i]:0),0)),"nonaffine");
const spectrum=all.filter(h=>w(h)===5&&bins(h,gs)===0); // all such words, including stabilizer
const stabFull=spectrum.filter(h=>all.every(e=>bins(e,gs)!==0||!sym(h,e)));
for(const h of all.filter(h=>w(h)===5&&!stabFull.includes(h))){
 req(all.reduce((c,e)=>c+(chosen(e)?1-2*sym(e,h):0),0)===0,"invisible coefficient");
}
const diff=Array(6).fill(0);
for(const e of all)diff[5-w(e)]+=+chosen(e)-+(!sym(e,a)&&!sym(e,z));
req(diff.join() === "3,-2,-4,2,1,0","nonlinear advantage polynomial");
console.log("Distance 2: 104 linear equalizers (72 with a common omitted qubit). Distance 3: 70, all with a common omitted qubit. Nonlinear advantage = x^5 (t-1)^2 (t+1)(t+3).");
