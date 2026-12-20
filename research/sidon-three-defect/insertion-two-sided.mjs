const check=(x,m)=>{if(!x)throw Error(m)};
let fibers=0,orbits=0,accepted=0;
for(const [V,base] of [[7,[0,1,3]],[13,[0,1,3,9]],[21,[0,1,4,14,16]],[31,[0,1,3,8,12,18]],[57,[0,1,3,13,32,36,43,52]]]){
 for(let cut=0;cut<V;cut++){
  const D=base.map(x=>(x-cut+V)%V).sort((a,b)=>a-b), m=D.length, diff=new Map();
  for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(i!==j){
   const d=(D[i]-D[j]+V)%V;check(!diff.has(d),"perfect");diff.set(d,[i,j]);
  }
  check(diff.size===V-1,"all residues");
  const F=[0,...D.flatMap((x,i)=>[V*i-m*x,V*(i+1)-m*x])];
  const dv=Math.max(...F)-Math.min(...F); // V times interval discrepancy
  for(let X=0;X<V;X++){
   if(D.includes(X))continue;fibers++;
   const Y=Math.min(X,V-X); const g=y=>y<X?X-2*y:2*y-X-V;
   const U=D.map(y=>diff.get((X-y+V)%V));
   const W=new Set(), T=[];
   for(let j=0;j<m;j++){
    const [i,k]=U[j];check(U[i][0]===j&&U[i][1]===k,"involution");
    if(i<j)continue;
    check(!W.has(k),"distinct witnesses");W.add(k);
    const gap=X+D[k]-D[i]-D[j], z=D[k];
    if(gap!==0){
     check(gap===V||gap===-V,"wind");
     check((D[i]<X)===(D[j]<X),"same side");
     const cost=D[i]<X?V-z:z;
     check(g(D[i])+g(D[j])===2*cost,"paid potential");
    }
    T.push([i,j,k,gap]);orbits++;
   }
   check(V*Math.abs(D.reduce((s,y)=>s+g(y),0))<=(2*V+Math.abs(2*X-V))*dv,"discrepancy potential");
   for(let mask=0;mask<1<<m;mask++){
    if(T.some(([i,j,k,e])=>e===0&&(mask>>i&1)&&(mask>>j&1)&&(mask>>k&1)))continue;
    const d=m-mask.toString(2).replace(/0/g,"").length;
    // Relaxation: every intact orbit wraps; no other Sidon constraints required.
    const n=m-4*d, gamma=Math.max(X,V-X);
    if(n*V>4*dv)check((n*V-4*dv)**2<=8*m*((2*V+Math.abs(2*X-V))*dv+4*d*gamma*V),"integrated finite inequality");
    const left=T.filter(([i,j,k])=>(mask>>i&1)&&(mask>>j&1)&&(mask>>k&1)&&D[i]<X).reduce((n,[i,j])=>n+1+(i!==j),0);
    const right=T.filter(([i,j,k])=>(mask>>i&1)&&(mask>>j&1)&&(mask>>k&1)&&D[i]>X).reduce((n,[i,j])=>n+1+(i!==j),0);
    const a=Math.max(0,(X<=V-X?left:right)*V-2*dv);
    const b=Math.max(0,(X<=V-X?right:left)*V-2*dv);
    const G=2*V+Math.abs(2*X-V);
    check(a<=m*Y,"clipped small-side count");
    check(a*a+b*b<=4*m*(G*dv+4*d*gamma*V),"two-sided finite inequality");
    const q=Math.max(0,n*V-4*dv);
    const upper=8*m*G*dv+32*d*m*V*V;
    check(q*q+16*d*V*q-64*d*d*V*V<=upper,"position-free finite inequality");
    accepted++;
   }
  }
 }
}
console.log({fibers,orbits,accepted});
