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

const abs=x=>Math.abs(x);
let cuts=0,prefixes=0,identities=0;
for(const p of [3,5,7,11,13,17,19,23,29]){
 const [v,D]=core(p),m=D.length;
 check(v===m*m-m+1,"parameters");
 const s=Math.max(2,Math.floor(Math.sqrt(m)));
 const k=Math.min(s,Math.max(1,Math.floor(Math.sqrt(m)/2)));
 const Hs=[s,Math.min(v,2*s+1),Math.min(v,Math.floor(m*Math.sqrt(m)))];
 for(const H of new Set(Hs)){
  const counts=Array.from({length:v},(_,x)=>D.filter(a=>(a-x+v)%v<H).length);
  check(counts.reduce((z,x)=>z+x,0)===m*H,"window mean");
  check(counts.reduce((z,x)=>z+x*(x-1),0)===H*(H-1),"window second factorial");
  for(let x=0;x<v;x++){
   const B=D.map(a=>(a-x+v)%v);
   const d=B.map(a=>a<s?0:Math.min(a-s+1,v-a)).sort((a,b)=>a-b);
   const lower=d.slice(0,k).reduce((a,b)=>a+b,0);
   let sum=0;
   for(let t=0;t<=Math.max(...d);t++){
    const n=d.filter(a=>a<=t).length;
    sum+=Math.max(0,k-n);prefixes++;
    const w=s+2*t;
    if(w<=H&&v*n>m*H){
     check((H-w+1)*(v*n-m*H)**2<=(m-1)*H*(v-H)*v,"uniform window budget");
    }
   }
   check(sum===lower,"layer cake");identities++;
   const near=B.filter(a=>a<s),vacant=Array.from({length:s},(_,i)=>i).filter(a=>!B.includes(a));
   const outside=B.filter(a=>a>=s).sort((a,b)=>Math.min(a-s+1,v-a)-Math.min(b-s+1,v-b));
   for(let i=0,z=0;i<Math.max(0,k-near.length);i++){
    z+=Math.min(abs(outside[i]-vacant[i]),v-abs(outside[i]-vacant[i]));
    if(i+1===k-near.length)check(lower<=z&&z<=lower+k*(s-1),"constructive upper");
   }
   cuts++;
  }
 }
}
console.log({cuts,prefixes,identities});
