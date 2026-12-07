// node cocomparability-replay.js
const pop = x=>x?1+pop(x&(x-1)):0;
function comps(a,mask){
 const c=[];
 while(mask){let z=mask&-mask;
  for(let p=0;p<a.length;p++)for(let i=0;i<a.length;i++)if(z>>i&1)z|=a[i]&mask;
  c.push(z);mask^=z;
 } return c;
}
function test(up){
 const n=up.length,F=(1<<n)-1;
 const a=up.map((r,i)=>{let d=0;for(let j=0;j<i;j++)d|=(up[j]>>i&1)<<j;return F^(1<<i)^r^d});
 if(comps(a,F).length!==1||a.every(x=>pop(x)===n-1))return null;
 let k=n-1,b=1,sc=-n;const cuts=[];
 for(let s=0;s<F;s++){
   const c=comps(a,F^s),m=c.length,h=pop(s);
   if(m>=2){k=Math.min(k,h);sc=Math.max(sc,m-h);cuts.push([s,c]);}
   if(m===1){let d=0;for(let i=0;i<n;i++)if(!(s>>i&1))d+=pop(a[i]&~s);
    if(d===2*(n-h-1))b=Math.max(b,n-h-1);
   }
 }
 const ends=Array(F+1).fill(0), p=Array(F+1).fill(0);
 for(let z=1;z<=F;z++){
  for(let i=0;i<n;i++)if(z>>i&1){
   const bit=1<<i;
   if(z===bit||ends[z^bit]&a[i])ends[z]|=bit;
  }
  if(ends[z])p[z]=1;
  else{
   const first=z&-z; p[z]=n;
   for(let y=z;y;y=(y-1)&z)if((y&first)&&ends[y])p[z]=Math.min(p[z],1+p[z^y]);
  }
 }
 if(p[F]!==Math.max(1,sc))throw Error('path-cover transfer');
 if(b<=2*k+1&&(sc>b-k||p[F]>Math.max(1,b-k)))throw Error('scattering');
 for(const [s,c] of cuts){
  if(2*c.length>2*b+(b-1)*(Math.floor(pop(s)/k)-1))throw Error('cut bound');
  c.sort((x,y)=>(x&-x)-(y&-y));
  const rows=[];
  for(let i=0;i<n;i++)if(s>>i&1){
    let below=0;
    for(const x of c){let all=true;for(let j=0;j<n;j++)if((x>>j&1)&&!(up[j]>>i&1))all=false;if(all)below++;}
    const p=below, q=below+c.filter(x=>x&a[i]).length;
    for(let j=0;j<c.length;j++)if(Boolean(c[j]&a[i])!==(p<=j&&j<q))throw Error('row interval');
    rows.push([i,p,q]);
  }
  for(const [i,p,q] of rows)for(const [j,v,w] of rows)if(i<j&&((a[i]>>j&1)||c.some(x=>(x&a[i])&&(x&a[j])))){
   if(q<v||w<p||Math.abs(p+q-v-w)>b-1)throw Error('edge step');
  }
 }
 return {cuts:cuts.length,k,b,sc};
}
const count=[0,0,0];
for(let n=2;n<=6;n++){
 const e=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e.push([i,j]);
 const seen=new Set();
 for(let x=0;x<1<<e.length;x++){
  const up=Array(n).fill(0);
  for(let j=0;j<e.length;j++)if(x>>j&1)up[e[j][0]]|=1<<e[j][1];
  for(let i=n-2;i>=0;i--)for(let j=i+1;j<n;j++)if(up[i]>>j&1)up[i]|=up[j];
  const token=up.join(',');if(seen.has(token))continue;seen.add(token);
  const z=test(up);if(z){count[0]++;count[1]+=z.cuts;count[2]+=z.b<=2*z.k+1;}
 }
}
let sharp=0;
for(let k=1;k<=4;k++)for(let b=2;b<=2*k+1;b++){
 const n=k+b,up=Array(n).fill(0);
 for(let i=k;i<n;i++)for(let j=i+1;j<n;j++)up[i]|=1<<j;
 const q=test(up);
 if(q.k!==k||q.b!==b||q.sc!==b-k)throw Error('sharpness');
 sharp++;
}
console.log({connectedPosets:count[0],cuts:count[1],pathCoverRange:count[2],sharp});
