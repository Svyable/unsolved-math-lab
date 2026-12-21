const N=12;
const assert=(x)=>{if(!x)throw Error("packing check failed")};
let sidon=0, checks=0;
for(let mask=1;mask<1<<N;mask++){
  const xs=Array.from({length:N},(_,i)=>i).filter(i=>mask&(1<<i)), ds=new Set();
  let ok=true;
  for(let i=0;i<xs.length;i++)for(let j=0;j<i;j++){
    const d=xs[i]-xs[j]; if(ds.has(d))ok=false; ds.add(d);
  }
  if(!ok)continue;
  sidon++;
  for(let l=0;l<=N;l++)for(let r=l;r<=N;r++){
    const bins=[xs.filter(x=>x<l),xs.filter(x=>l<=x&&x<r),xs.filter(x=>x>=r)].filter(b=>b.length);
    for(let h=1;h<=N;h++){
      const lengths=bins.map(b=>b.at(-1)-b[0]+h);
      const den=lengths.reduce((p,d)=>p*BigInt(d),1n);
      const num=bins.reduce((p,b,i)=>p+den/BigInt(lengths[i])*BigInt(b.length**2),0n);
      assert(BigInt(h)*num<=BigInt(h+xs.length-1)*den);
      let moment=0, expected=h*xs.length;
      for(const b of bins){
        const a=Array(N+h).fill(0);
        for(const x of b)for(let k=0;k<h;k++)a[x+k]++;
        moment+=a.reduce((s,t)=>s+t*t,0);
        for(let i=0;i<b.length;i++)for(let j=0;j<i;j++)expected+=2*Math.max(0,h-b[i]+b[j]);
      }
      assert(moment===expected&&moment<=h*(h+xs.length-1));
      checks++;
    }
  }
}
console.log({sidon,checks});
