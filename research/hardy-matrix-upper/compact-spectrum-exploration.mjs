// Exploratory midpoint quadrature, never used to certify the theorem.
function objective(atoms,dust,N=4096){
  let out=atoms.map(()=>0), qd=0;
  for(let j=0;j<N;j++){
    const s=(j+0.5)/N, t=s/(1-s), T=2*t*t,
          z=Math.exp(-dust*T/2-atoms.reduce((q,b)=>q+Math.log1p(T*b)/2,0))*
            (2/Math.sqrt(Math.PI))/(N*(1-s)**2);
    out=out.map((x,i)=>x+z*Math.sqrt(atoms[i])/(1+T*atoms[i]));
    qd+=z*Math.sqrt(dust);
  }
  return (out.reduce((x,g)=>x+g*g,qd*qd))**2+2*out.reduce((x,g)=>x+g**4,0);
}
const assert=(p,s)=>{if(!p)throw Error(s);};
const spike=objective([1],0);
assert(Math.abs(spike-12/Math.PI**2)<1e-7,"rank-one control");
const t=objective([.5,.5],0);
assert(Math.abs(t-Math.PI**2/8)<1e-7,"rank-two control");
assert(objective([1/1.028,...Array(5).fill((.028/5)/1.028)],0)>t,"known rank-six witness");
const d=.02394/1.02394, best=objective([1-d],d);
assert(best>t,"one-spike diffuse candidate");
for(const k of [8,32,128]){
 const x=objective([1-d,...Array(k).fill(d/k)],0,1024);
 console.log("flat-tail count",k,"quartic",x);
}
let candidate={v:0};
for(let i=0;i<=100;i++){
 const a=i/100;
 for(let j=0;j<=Math.min(i,100-i);j++){
   const b=j/100;
   const v=objective([a,b],1-a-b,768);
   if(v>candidate.v)candidate={a,b,v};
 }
}
console.log("single-spike diffuse candidate",best,"coarse two-spike scan",candidate);
