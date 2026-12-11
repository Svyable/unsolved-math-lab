// Exact integer replay. No Lean or asymptotic certification claimed.
function replay() {
  const check=(ok,msg)=>{if(!ok)throw Error(msg)};
  const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
  const hist=a=>{const p=new Map();for(const [x,y] of pairs(a)){const d=y-x;if(!p.has(d))p.set(d,[]);p.get(d).push([x,y])}return p};
  const isSidon=a=>[...hist(a).values()].every(p=>p.length===1);
  let good=0,bad=0;const sum=Array(10).fill(0);
  for(const a of pairs([1,2,3,4,5]))for(const b of pairs([6,7,8,9,10])){
    const A=[...a,...b];if(isSidon(A))good++;else bad++;
    for(const [d,p] of hist(A))sum[d]+=p.length;
  }
  const numerators=[24,23,22,21,20,16,12,8,4];
  check(good===34&&bad===66,"sample census");
  check(sum.slice(1).every((v,i)=>v===4*numerators[i]),"uniform histogram");
  const law=[[[1,2,7,8],928],[[1,2,9,10],191],[[1,3,6,8],1593],[[1,3,7,9],1194],[[1,4,7,10],438],[[1,5,6,9],984],[[1,5,6,10],651],[[2,5,6,9],1128],[[4,5,6,7],893]];
  check(law.reduce((s,[,w])=>s+w,0)===8000,"probability normalization");
  const weighted=Array(10).fill(0);
  for(const [A,w] of law){check(w>0&&A.filter(x=>x<=5).length===2&&!isSidon(A),"non-Sidon support");
    for(const [d,p] of hist(A))weighted[d]+=w*p.length;
  }
  check(weighted.slice(1).every((v,i)=>v===320*numerators[i]),"identical expected histogram");
  const A=[0,1,15,19,22,28,43,54,56],N=57,L=19,w=8,P=hist(A);
  for(let i=0;i<3;i++)check(A.filter(x=>i*L<=x&&x<(i+1)*L).length===3,"balanced m=3 block");
  const left=A.filter(x=>x<=w),right=A.filter(x=>x>=N-1-w),bulk=A.filter(x=>!left.includes(x)&&!right.includes(x));
  const I=[...pairs(left),...pairs(right)].map(([x,y])=>y-x);
  const seams=left.flatMap(a=>right.map(b=>({a,b,d:N+a-b})));
  check(new Set(I).size===I.length&&new Set(seams.map(x=>x.d)).size===seams.length,"endpoint injection");
  for(const d of [...I,...seams.map(s=>s.d),...seams.map(s=>s.b-s.a)])check(P.get(d)?.length===1,"unique endpoint and seam owner");
  const escape=seams.filter(s=>!I.includes(s.d)).map(({a,b,d})=>{
    const [x,y]=P.get(d)[0];check(bulk.includes(x)&&bulk.includes(y),"bulk owner");
    const g=y-a,h=b-x;check(g+h===N&&g!==h&&P.get(g)?.length===1&&P.get(h)?.length===1,"alternate partner");
    return {a,b,d,x,y,g,h};
  }).sort((a,b)=>a.x-b.x);
  check(escape.length===2&&escape[0].y===escape[1].x,"composable path");
  const span=escape[0].d+escape[1].d;
  check(span===escape[1].y-escape[0].x&&P.get(span)?.length===1,"path span uniqueness");
  check(2738*escape.length+1369*(left.length-right.length)**2>=(left.length+right.length)**2,"escape scalar");
  const collisions=[...P].filter(([,v])=>v.length>1).sort((a,b)=>a[0]-b[0]);
  check(JSON.stringify(collisions.map(([d])=>d))===JSON.stringify([13,15,21,28]),"collision list");
  return {good,bad,expectedNumerators:numerators,expectedDenominator:25,nonSidonLawWeights:law,lawDenominator:8000,A,left,right,bulk,I,seams,escape,span,collisions};
}
console.log(JSON.stringify(replay(), null, 2));
