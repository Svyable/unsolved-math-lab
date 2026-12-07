// node numerical-search.mjs (scouting only, not a certificate)
function data(n,N=100){
 let f=[];
 for(let j=0;j<=N;j++) {
   const t=j/N, v=t===1?0:t/(1-t), w=j===0||j===N?1:(j%2?4:2);
   f.push([v*v,w/(3*N)]);
 }
 return f;
}
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
function value(b,grid,F){
 const c=b.map(x=>x*x);
 let len=0;
 for(let j=0;j<grid.length;j++){
  const[v,w]=grid[j];
  if(j===0){len+=w*dot(b,b);continue;}
  if(j===grid.length-1){len+=w;continue;}
  let d=0;for(const x of c)d+=Math.log1p(2*x*v);
  len+=w*-Math.expm1(-d/2)*(1+1/Math.sqrt(v))**2;
 }
 len/=Math.sqrt(Math.PI);
 let l=0,h=Math.max(...b)*4;
 function A(v){return 2*Math.sinh(Math.asinh(v*3*Math.sqrt(6)/2)/3)/Math.sqrt(6);}
 for(let z=0;z<24;z++){
   const m=(h+l)/2;
   if(b.reduce((s,x)=>s+A(x*m)**2,0)>1)h=m;else l=m;
 }
 let a=b.map(x=>A(x*(h+l)/2));
 return F*dot(a,b)/(len*(dot(a,a)**2+2*a.reduce((t,x)=>t+x**4,0))**.25);
}
let s=2131;
const rand=()=>((s=(Math.imul(s,1664525)+1013904223)>>>0)/4294967296);
const gam=[0,Math.sqrt(2/Math.PI),Math.sqrt(Math.PI/2)];
for(let n=3;n<=24;n++)gam[n]=gam[n-2]*(n-1)/(n-2);
let result=[];
for(const n of [3,4,5,6,8,12,24]){
 const grid=data(n,120), F=(n*(n+2))**.25*gam[n]/n;
 const norm=b=>{let m=Math.max(...b);return b.map(x=>x/m)};
 let best=[0,null];
 for(let j=0;j<600;j++){
  let b=j===0?Array(n).fill(1):norm(Array.from({length:n},()=>rand()**(1+j%12)));
  const v=value(b,grid,F);
  if(v>best[0])best=[v,b];
 }
 result.push({n,best});
}
console.log(result.map(({n,best:[ratio]})=>({n,ratio})));