// Deterministic mathematical controls; independent of Lean certification.
function runControls() {
  const check=(b,label)=>{if(!b) throw new Error(label)};
  const card=a=>new Set(a).size;
  let seed=0x6501143;
  const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0; return Math.floor(seed*n/4294967296)};
  const choose=(n,k)=>{if(k<0||n<k)return 0; let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return Math.round(v)};
  const subsets=(a,k)=>{const out=[];function rec(i,s){if(s.length===k){out.push(s);return}for(let j=i;j<=a.length-k+s.length;j++)rec(j+1,[...s,a[j]])}rec(0,[]);return out};
  const grid=(X,Y)=>X.flatMap(x=>Y.map(y=>[x,y]));
  const key=p=>p.join(",");
  function projection(X,Y,S) {
    check(card(S.map(key))===S.length,"repeated cell");
    const full=grid(X,Y), cellkeys=new Set(full.map(key));
    check(S.every(p=>cellkeys.has(key(p))),"cell outside grid");
    check(card(S.map(([x,y])=>y-x))===S.length,"lost difference injectivity");
    const fibers=Y.map(y=>S.filter(p=>p[1]===y).length);
    const m=Y.length?Math.min(...fibers):0;
    const delta=Y.length?Math.max(...fibers.map(n=>X.length-n)):0;
    const h=full.length-S.length;
    const b=card(full.map(([x,y])=>2*y-x));
    const e=card(S.map(([x,y])=>2*y-x));
    check(m*Y.length**2<=b*b,"fiber bound");
    check(b<=e+h,"deletion bound");
    check(Math.max(0,X.length-delta)*Y.length**2<=(e+h)**2,"column bound");
    check(Math.max(0,X.length-h)*Y.length**2<=(e+h)**2,"total-hole bound");
  }
  let structured=0,randomProjection=0;
  for(let r=1;r<=7;r++)for(let s=1;s<=7;s++) {
    const X=Array.from({length:r},(_,i)=>i),Y=Array.from({length:s},(_,j)=>r*j);
    const full=grid(X,Y), deleted=full.filter(([x,y])=>x!==(y/r)%r);
    projection(X,Y,full);structured++;
    projection(X,Y,deleted);structured++;
    projection(X.map(x=>3*x+5),Y.map(y=>3*y-2),deleted.map(([x,y])=>[3*x+5,3*y-2]));structured++;
  }
  for(let t=0;t<200;t++) {
    const X=[...new Set(Array.from({length:1+rng(8)},()=>rng(21)-10))];
    const Y=[...new Set(Array.from({length:1+rng(8)},()=>rng(21)-10))];
    const cells=grid(X,Y);
    for(let j=cells.length-1;j>0;j--){const k=rng(j+1);[cells[j],cells[k]]=[cells[k],cells[j]]}
    const used=new Set(), S=[];
    for(const [x,y] of cells)if(!used.has(y-x)&&rng(4)!==0){used.add(y-x);S.push([x,y])}
    projection(X,Y,S);randomProjection++;
  }
  projection([],[],[]);projection([],[0,1],[]);projection([0,1],[],[]);
  const badX=Array.from({length:10},(_,i)=>i), bad=grid(badX,badX);
  const badThird=card(bad.map(([x,y])=>2*y-x));
  check(10*10**2>badThird**2&&badThird===28,"injectivity falsifier vanished");

  const L=[1,3,5,11],R=[21,23,29,31];
  const cells=grid(L,R);
  const witness=[[1,23],[1,31],[3,21],[3,23],[3,29],[3,31],[5,21],[5,29],[11,21],[11,23]];
  check(card(witness.map(([x,y])=>y-x))===10&&card(witness.map(([x,y])=>(x+y)/2))===4,"ten-cell witness");
  let admitted=0,maxSize=0;
  for(let mask=0;mask<(1<<16);mask++) {
    const S=cells.filter((_,i)=>mask&(1<<i));
    if(card(S.map(([x,y])=>y-x))!==S.length)continue;
    const b=card(S.map(([x,y])=>(x+y)/2));
    for(let q=0;q<=5;q++)check(2*q*S.length<=4*(16-S.length)+q*(q+1)*b,"integer moment");
    if(b<=4){admitted++;maxSize=Math.max(maxSize,S.length);check(S.length<=10,"4-by-4 capacity")}
  }
  check(maxSize===10,"sharp capacity unattained");
  const nondistinct=grid([0,1,2,3],[10,11,12,13]);
  check(4*nondistinct.length>6*card(nondistinct.map(([x,y])=>x+y)),"gap deletion control");

  // Same-window null: projection data and individually distinct bounded
  // crossing strides still do not imply consecutive-multiple closure.
  const gL=[14,16,20,22], gM=[33,36,37,40], gR=[50,52,58,60], gN=24;
  const gCells=grid(gL,gR).filter(([u,z])=>gM.includes((u+z)/2)&&z-u<=2*gN);
  const gP=grid(gL,gM.filter(v=>2*v<=3*gN));
  const gQ=grid(gM.filter(v=>2*v>3*gN),gR);
  const gMarks=[...gL,...gM,...gR];
  check(gCells.length===10&&card(gCells.map(([u,z])=>(z-u)/2))===10,"bounded ten-track null");
  check(gP.length===8&&card(gP.map(([u,v])=>v-u))===8&&gP.every(([u,v])=>0<v-u&&v-u<=gN),"first cut null");
  check(gQ.length===8&&card(gQ.map(([w,z])=>z-w))===8&&gQ.every(([w,z])=>0<z-w&&z-w<=gN),"second cut null");
  check(gL.every(x=>0<x&&x<=gN)&&gM.every(x=>gN<x&&x<=2*gN)&&gR.every(x=>2*gN<x&&x<3*gN),"same open window");
  check(!gMarks.includes(2*33-20)&&!gMarks.includes(2*40-50),"closure deletion must fail");

  function reflect(a,L){return L.map(x=>2*a-x)}
  const eL=[1,2,3,4], eR=[16,17,18,19];
  check(reflect(10,eL).every(x=>eR.includes(x))&&4+12<1+16,"positive lower reflection cut");
  check(reflect(10,eR).every(x=>eL.includes(x))&&4+19<8+16,"positive upper reflection cut");
  const edgeR=[11,12,13,14];
  check(reflect(6,eL).every(x=>[8,9,10,...edgeR].includes(x))&&reflect(6,eL).includes(8)&&4+8===1+11,"lower strict-span falsifier");
  check(reflect(9,edgeR).every(x=>[...eL,5,6,7].includes(x))&&reflect(9,edgeR).includes(7)&&4+14===7+11,"upper strict-span falsifier");
  const threeL=[0,1,2], threeR=[7,8,9];
  check(reflect(3,threeL).every(x=>[4,5,6,...threeR].includes(x))&&
    reflect(4,threeL).every(x=>[5,6,...threeR].includes(x))&&
    reflect(6,threeR).every(x=>[...threeL,3,4,5].includes(x))&&
    2-0<7-4&&9-7<5-2,"three-point cardinality-guard falsifier");

  const weakL=[0,1,2,3], weakR=[8,9,10,11];
  check(reflect(4,weakL).every(x=>[5,6,7,...weakR].includes(x))&&
    reflect(5,weakL).every(x=>[6,7,...weakR].includes(x))&&
    reflect(7,weakR).every(x=>[...weakL,4,5,6].includes(x))&&
    3-0===8-5&&11-8===6-3,"both weak spans full-theorem falsifier");

  function energyCases(s) {
    const out=[];
    for(let g=0;g<s;g++)for(let l=0;l<=g;l++)for(let r=0;r<=g-l;r++) {
      const m=g-l-r;
      for(const t of [s-1,s]) {
        if(s>l*m||t>m*r||(s!==t&&t>Math.max(0,l-1)*m))continue;
        const b=m-(s-t);if(b<0)continue;
        for(let i=0;i<=m;i++){const j=m-i;for(let c=0;c<=l*r;c++) {
          if(2*t>l*i+j*r+c||t>l*i+c||t>j*r+c)continue;
          if(4*c<=Math.min(l,r)*(l*r-c)+6*b)out.push({s,t,l,m,r,i,j,c,b});
        }}
      }
    }
    return out;
  }
  const old=energyCases(13);
  const moment=p=>Array.from({length:p.c+1},(_,q)=>q).every(q=>2*q*p.c<=Math.min(p.l,p.r)*(p.l*p.r-p.c)+q*(q+1)*p.b);
  const newer=old.filter(moment);
  const sharpened=newer.filter(p=>!(p.l===4&&p.r===4&&p.b<=4)||p.c<=10);
  check(old.length===51&&newer.length===39&&sharpened.length===36,"profile regression");
  check(sharpened.some(p=>[p.s,p.t,p.l,p.m,p.r,p.i,p.j,p.c,p.b].join(",")==="13,13,4,4,4,2,2,10,4"),"remaining wall missing");

  function incidence(edges) {
    const m=edges.length, V=[...new Set(edges.flat())];
    const deg=V.map(v=>edges.filter(e=>e.includes(v)).length);
    const p7=m<7||subsets(Array.from({length:m},(_,i)=>i),7).every(T=>
      V.some(v=>V.some(w=>T.every(i=>edges[i].includes(v)||edges[i].includes(w)))));
    const moment=deg.reduce((s,d)=>s+choose(d,4),0);
    if(p7&&m>=7) {
      check(choose(m,4)<=35*moment,"fourth moment");
      const delta=deg.length?Math.max(...deg):0;
      const k=edges.length?Math.max(...edges.map(e=>e.length)):0;
      check((m-1)*(m-2)*(m-3)<=35*k*Math.max(0,delta-1)*Math.max(0,delta-2)*Math.max(0,delta-3),"incidence corollary");
    }
    return {p7,moment,m};
  }
  const sharp=Array.from({length:7},(_,i)=>[i<4?0:1,i+2]);
  const sharpResult=incidence(sharp);
  check(sharpResult.p7&&sharpResult.moment===1&&choose(7,4)===35,"sharp coefficient");
  check(34*sharpResult.moment<choose(7,4),"coefficient falsifier");
  const six=incidence(Array.from({length:6},(_,i)=>[i]));
  check(six.p7&&choose(6,4)>35*six.moment,"seven guard falsifier");
  const seven=incidence(Array.from({length:7},(_,i)=>[i]));
  check(!seven.p7&&choose(7,4)>35*seven.moment,"P7 deletion falsifier");
  incidence(subsets([0,1,2,3,4],3));
  incidence(subsets([0,1,2,3,4,5],4));
  let randomP7=0;
  for(let t=0;t<200;t++) {
    const v=4+rng(4), k=1+rng(Math.min(v,4));
    let all=subsets(Array.from({length:v},(_,i)=>i),k);
    for(let j=all.length-1;j>0;j--){const q=rng(j+1);[all[j],all[q]]=[all[q],all[j]]}
    const m=Math.min(all.length,7+rng(4));
    const got=incidence(all.slice(0,m));if(got.p7&&m>=7)randomP7++;
  }
  return {
    status:"PASS",
    projection:{structured,seeded:randomProjection,boundaries:3,injectivity_falsifier:{lhs:1000,rhs:784}},
    midpoint:{subsets_tested:65536,admitted_distinct_gap_four_midpoint_subsets:admitted,max_capacity:maxSize,moments_q:"0..5"},
    reflection:{positive_controls:2,strict_span_falsifiers:2,cardinality_guard_falsifiers:1,weak_span_full_falsifiers:1,bounded_window_null:{N:24,tracks:10,missing_successor:46,missing_predecessor:30}},
    scalar_profiles:{old_q2:old.length,all_integer_moments:newer.length,sharp_4x4:sharpened.length,interpretation:"computational relaxation, not a Hall proof"},
    incidence:{sharp_rank:2,sharp_edges:7,sharp_coefficient:35,seeded:200,nonvacuous_seeded_P7:randomP7,negative_controls:3}
  };
}
console.log(JSON.stringify(runControls(), null, 2));
