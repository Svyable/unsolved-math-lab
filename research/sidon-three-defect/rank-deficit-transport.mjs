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

let sections=0,count=0,shifts=0,matchingControls=0;
const primes=[3,5,7,11,13,17,19,23,29,31,37];
const cores=new Map(primes.map(p=>[p,core(p)]));
for(let i=1;i<primes.length;i++){
 const [v,D]=cores.get(primes[i]), m=D.length;
 for(const j of new Set([i-1,Math.floor(i/2)])){
  const [w,E]=cores.get(primes[j]), n=E.length, d=m-n, g=v-w;
  check(g===d*(m+n-1),"exact gap");
  const h=Math.min(n,Math.floor(w/2));
  const rep=new Map();
  for(const a of E)for(const b of E)if(a!==b){
   const diff=(b-a+w)%w;check(!rep.has(diff),"smaller perfection");rep.set(diff,[a,b]);
  }
  check(rep.size===w-1,"all modular distances");
  let holesSum=0,holeMin=Infinity;
  for(let y=0;y<w;y++){
   let loss=0;
   for(let k=1;k<=h;k++){
    const [a,b]=rep.get(k);if((a+y)%w>(b+y)%w)loss++;
   }
   holesSum+=loss;holeMin=Math.min(holeMin,loss);shifts++;
  }
  check(2*holesSum===h*(h+1)&&2*w*holeMin<=h*(h+1),"holes through h");
  for(let x=0;x<v;x++){
   const A=D.map(a=>(a+x)%v).sort((a,b)=>a-b);
   const F=[0,...A.flatMap((a,k)=>[v*k-m*a,v*(k+1)-m*a])];
   const dvd=Math.max(...F)-Math.min(...F);
   const distances=A.map(a=>a<w?0:Math.min(a-w+1,v-a)).sort((a,b)=>a-b);
   const closest=distances.slice(0,n).reduce((a,b)=>a+b,0);
   let cascade=0,lower=0;
   for(let t=0;g>2*t;t++){
    const len=g-2*t;
    const c=A.filter(a=>a>=w+t&&a<v-t).length;
    check(c===distances.filter(a=>a>t).length,"deep interval");
    check(v*c>=m*len-dvd,"lower discrepancy");
    cascade+=Math.max(0,c-d);
    lower+=Math.max(0,m*len-dvd-d*v);
    count++;
   }
   check(cascade===closest&&v*cascade>=lower,"partial matching lower bound");
   if(lower>0)matchingControls++;
   sections++;
  }
 }
}
console.log({sections,count,shifts,matchingControls});
