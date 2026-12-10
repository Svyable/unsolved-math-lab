
const ck=(a,b)=>{if(!a)throw Error(b)};
let sets=0,windows=0,voids=0,flanks=0;
for(let v=2;v<=14;v++)for(let mask=1;mask<1<<v;mask++){
 const B=Array.from({length:v},(_,i)=>i).filter(i=>mask>>i&1);
 const D=new Set();let ok=true;
 for(let j=0;j<B.length;j++)for(let i=0;i<j;i++){const d=B[j]-B[i];if(D.has(d))ok=false;D.add(d);}
 if(!ok)continue;sets++;
 const n=B.length;
 const gaps=[];
 for(let j=1;j<B.length;j++)if(B[j]>B[j-1]+1)gaps.push([B[j-1]+1,B[j]]);
 for(let h=1;h<=v;h++){
  const S=v+h-1, mu=n*h;
  const X=Array.from({length:S},(_,i)=>B.filter(b=>b>=i-h+1&&b<=i).length);
  let R=0;for(let d=1;d<h;d++)if(!D.has(d))R+=h-d;
  const sq=X.reduce((s,x)=>s+(x*S-mu)**2,0);
  ck(sq===S*S*(n*h+h*(h-1)-2*R)-S*mu*mu,"exact weighted variance");windows++;
  const ids=new Set();
  for(const [a,b] of gaps)for(let t=a;t+h<=b;t++){const i=t+h-1;ck(X[i]===0&&!ids.has(i),"void");ids.add(i);voids++;}
  ck(ids.size*mu*mu<=sq,"all voids");
  for(const [a,b] of gaps)if(b-a>=h){
   for(let w=1;w<=Math.min(h,a,v-b,b-a);w++){
    const L=B.filter(x=>a-w<=x&&x<a).length, U=B.filter(x=>b<=x&&x<b+w).length;
    for(let j=1;j<=w;j++){
     ck(X[a-j+h-1]<=L&&X[b-h+j+h-1]<=U,"flank maximum");flanks++;
    }
   }
  }
 }
}
ck(24n*1600n>225n*(1n+140n),"third cluster upper contradiction"); // 24/225 > 1/1600+7/80
ck(121n*2000n>225000n,"penalty > 1/2000"); // 4*(1/1000)*(11/30)^2
console.log({sets,windows,voids,flanks});
