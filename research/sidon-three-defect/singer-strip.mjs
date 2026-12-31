const fixtures=[[2,[0,1,3]],[3,[0,1,3,9]],[4,[0,1,4,14,16]]];
const gcd=(a,b)=>b?gcd(b,a%b):a;
const ck=(x)=>{if(!x)throw Error("Singer certificate failed")};
let variance=0,windows=0,automorphisms=0;
for(const [q,D] of fixtures){
 const v=q*q+q+1,k=q+1;
 for(let u=1;u<v;u++)if(gcd(u,v)===1){
  automorphisms++;
  const a=D.map(x=>x*u%v), d=new Set(a.flatMap(x=>a.filter(y=>x!==y).map(y=>(x-y+v)%v)));
  ck(a.length===k&&d.size===v-1&&!d.has(0));
  const row=h=>Array.from({length:v},(_,s)=>a.filter(x=>(x-s+v)%v<h).length);
  const rows=Array.from({length:v+1},(_,h)=>row(h));
  for(let H=1;H<=v;H++){
   ck(rows[H].reduce((n,x)=>n+(v*x-k*H)**2,0)===v*q*H*(v-H));
   variance++;
   for(let w=1;w<=H;w++)for(const m of rows[w]){
    const x=Math.max(0,v*m-k*H);
    ck((H-w+1)*x*x<=v*q*H*(v-H));windows++;
   }
  }
 }
}
console.log({automorphisms,variance,windows});
