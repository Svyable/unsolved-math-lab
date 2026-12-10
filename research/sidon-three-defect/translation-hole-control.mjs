// Exact cyclic translations, endpoint occupancy, and short holes.
const check=(b,m)=>{if(!b)throw Error(m)};
// Enumerate a projective orbit for a companion matrix over F_p.
// Full projective period is tested, as is perfection of the line's orbit indices.
function core(p){
 const v=p*p+p+1, mod=x=>(x%p+p)%p;
 const inv=x=>{for(let a=1;a<p;a++)if(mod(a*x)===1)return a;throw Error("inverse")};
 const norm=a=>{const u=inv(a.find(x=>x));return a.map(x=>mod(u*x))};
 for(let a=1;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++){
  let x=[1,0,0],D=[];
  for(let k=0;k<v;k++){
   if(x[2]===0)D.push(k);
   x=norm([mod(a*x[2]),mod(x[0]+b*x[2]),mod(x[1]+c*x[2])]);
   if(x[0]===1&&x[1]===0&&x[2]===0){if(k===v-1)return [v,D];break;}
  }
 }
 throw Error("no full projective orbit");
}
let translations=0,widths=0,certs=0,maxM=0;
for(const p of [3,5,7,11,13,17,19,23,29,31,37,41]){
 const [v,D]=core(p), m=D.length, set=new Set(D);maxM=m;
 check(m===p+1&&v===m*m-m+1,"parameters");
 const rep=new Map();
 for(const a of D)for(const b of D)if(a!==b){
  const d=(b-a+v)%v;check(!rep.has(d),"duplicate");rep.set(d,[a,b]);
 }
 check(rep.size===v-1,"perfection");
 const available=[...new Set([2,Math.min(8*m,Math.floor(v/2)),Math.floor(v/2)])];
 const hs=[...new Set([1,m,Math.floor(m*Math.sqrt(m)),Math.floor(v/2)])];
 const rows=[];
 for(let t=0;t<v;t++){
  const B=D.map(a=>(a+t)%v);
  check(t===0||B.filter(a=>set.has(a)).length===1,"overlap");
  const holes=hs.map(h=>{
   let z=0;for(let d=1;d<=h;d++){
    const [a,b]=rep.get(d); if((b+t)%v<(a+t)%v)z++;
   }return z;
  });
  rows.push({B,holes});translations++;
 }
 for(let i=0;i<hs.length;i++)check(2*rows.reduce((s,r)=>s+r.holes[i],0)===hs[i]*(hs[i]+1),"exact mean holes");
 for(const w of available){
  widths++;
  const left=r=>r.B.filter(a=>a<w).length, right=r=>r.B.filter(a=>a>=v-w).length;
  for(const x of [left,right]){
   check(rows.reduce((s,r)=>s+x(r),0)===m*w,"mean occupancy");
   check(rows.reduce((s,r)=>s+x(r)*(x(r)-1),0)===w*(w-1),"second factorial moment");
  }
  if(w!==8*m)continue;
  const good=rows.filter((r,t)=>t&&left(r)>=2&&right(r)>=2);
  check(49*(good.length+1)>=33*v&&2*good.length>=v,"eligible translations");
  for(let i=0;i<hs.length;i++){
   const h=hs[i];
   check(good.some(r=>v*r.holes[i]<=h*(h+1)),"one translation controls the whole prefix");
   certs++;
  }
 }
}
console.log({translations,widths,certs,maxM});
