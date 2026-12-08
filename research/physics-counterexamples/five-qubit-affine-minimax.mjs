// QN-18: complete affine-coset weight census, not just equalizers.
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

const expected=[
 {"223":8,"234":40,"245":40,"333":8,"335":20,"344":48,"355":32,"445":56,"555":4},
 {"333":70,"335":90,"355":90,"555":6}
];
for(const [i,[gg,ll,d]] of specs.entries()){
 const gs=gg.map(enc),[a,b]=ll.map(enc);
 const stab=Array.from({length:16},(_,j)=>gs.reduce((v,g,i)=>j>>i&1?plus(v,g):v,[0,0,0,0,0]));
 req(new Set(stab.map(x=>x.join(""))).size===16,"rank");
 req(gs.every(g=>[...gs,a,b].every(h=>!sym(g,h)))&&sym(a,b),"logical basis");
 req(Math.min(...all.filter(e=>!bins(e,gs)&&bins(e,[a,b])).map(w))===d,"distance");
 const census={};
 for(const g of stab)for(const h of stab){
  const x=plus(a,g),z=plus(b,h),xz=plus(x,z);
  const profile=[w(x),w(z),w(xz)].sort((i,j)=>i-j);
  const key=profile.join("");
  census[key]=(census[key]||0)+1;
  req(profile.every((v,j)=>v>=(i===0?[2,2,3]:[3,3,3])[j]),"componentwise lower bound");
 }
 req(JSON.stringify(census)===JSON.stringify(expected[i]),"complete census");
}
console.log("All 512 representative pairs checked. Minimizing profiles: 223 (8), 333 (70).");

const gs=specs[0][0].map(enc), ll=specs[0][1].map(enc);
const dec=[0,0,0,0,2,2,1,2,1,1,0,0,3,3,1,2];
const chosen=e=>bins(e,ll)===dec[bins(e,gs)];
const score=all.filter(chosen);
for(let s=0;s<16;s++) req(score.filter(e=>bins(e,gs)===s).length===16,"syndrome balance");
for(const h of all.filter(h=>w(h)===5))
 req(score.reduce((c,e)=>c+1-2*sym(h,e),0)===0,"all full-weight modes vanish");
const z=plus(ll[1],gs[2]),counts=Array(6).fill(0);
for(const e of all)counts[5-w(e)]+=+chosen(e)-+(!sym(e,ll[0])&&!sym(e,z));
req(counts.join()==="3,-2,-4,2,1,0","strict advantage coefficients");
console.log("Nonlinear equalizer works without histogram calibration; all full-weight coefficients vanish.");
