// Exact pairwise-calibration minimax replay. Run: node marginal-lp.mjs

const C=(n,j)=>{if(j<0||j>n)return 0n;let r=1n;for(let i=1;i<=j;i++)r=r*BigInt(n+1-i)/BigInt(i);return r;};
function pair(n,P,Q){
 const r=(n-1)/2,D=Q**BigInt(n),q=w=>P**BigInt(w)*(Q-P)**BigInt(n-w);
 const rows=Array.from({length:r+1},(_,w)=>({m:C(n,w),h:BigInt(n-2*w),L:q(w),R:q(n-w)}));
 let need=BigInt(n)*(Q-2n*P)*Q**BigInt(n-1),B=0n;
 const nominal=rows.reduce((z,x)=>z+x.m*x.R,0n);
 const total=rows.reduce((z,x)=>z+x.m*x.h*(x.L+x.R),0n);
 for(let w=0;w<rows.length;w++){
  const {m,h,L,R}=rows[w], cap=m*h*(L+R);
  if(need<=cap) {
    const val=D*h-B*h-need;
    return {val,den:2n*D*h, threshold:w,nominal,majWorst:total-BigInt(n)*(Q-2n*P)*Q**BigInt(n-1),D,rows};
  }
  need-=cap;B+=m*(L+R);
 }
 throw Error("infeasible");
}

const abs=x=>x<0n?-x:x;
function verify(n,P,Q){
 const R=pair(n,P,Q), {rows,D,threshold:w}=R;
 const H=rows[w].h, target=BigInt(n)*(Q-2n*P)*Q**BigInt(n-1);
 const caps=rows.map(x=>x.m*(x.L+x.R));
 // Independent exact vertex enumeration of signed aggregate contrasts.
 // Fix one free coordinate, all others at breakpoints -cap, 0, +cap.
 let bestNum=null,bestDen=1n,trials=0;
 for(let f=0;f<rows.length;f++){
  const hf=rows[f].h;
  function dfs(j,left,cost){
   if(j===rows.length){
    if(abs(left)<=caps[f]*hf){
     const c=cost*hf+abs(left);trials++;
     if(bestNum===null || c*bestDen<bestNum*hf){bestNum=c;bestDen=hf;}
    }
    return;
   }
   if(j===f){dfs(j+1,left,cost);return;}
   for(let a of [-caps[j],0n,caps[j]])dfs(j+1,left-rows[j].h*a,cost+abs(a));
  }
  dfs(0,target,0n);
 }
 if(bestNum===null||R.val*(2n*D*bestDen)!==(D*bestDen-bestNum)*R.den)throw Error("vertex mismatch");
 // Verify explicit least-favorable law and clipped-decoder witness.
 const z=caps.map((s,i)=>i<w? s*H:0n);
 z[w]=target-z.reduce((a,x,i)=>a+x*rows[i].h,0n)/H;
 if(z[w]<0n||z[w]>caps[w]*H)throw Error("threshold infeasible");
 if(z.reduce((a,x,i)=>a+x*rows[i].h,0n)!==target*H)throw Error("wrong marginal");
 const g=rows.map(({h})=>h<H?h:H);
 const payoff=z.reduce((a,x,i)=>a+x*g[i],0n);
 if(payoff!==(D*H-R.val)*H)throw Error("payoff mismatch");
 const lower=target*H-caps.reduce((a,s,i)=>a+(rows[i].h-g[i])*s*H,0n);
 if(lower!==payoff)throw Error("dual witness mismatch");
 // Check every low-order marginal and exact syndrome bin under the
 // constructed exchangeable law, including nontrivial p and p=1/2.
 if(n<=9){
  const polys=Array.from({length:n},()=>0n), prs=Array(n*n).fill(0n);
  const factor=rows.reduce((s,x)=>s*x.m,1n);
  const den=2n*H*D*factor, mask=(1<<n)-1;
  const weight=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
  let norm=0n;const bins=new Map();
  for(let x=0;x<=mask;x++){
    const a=weight(x), i=Math.min(a,n-a);
    const prob=(caps[i]*H+(a===i?z[i]:-z[i]))*(factor/rows[i].m);
    if(prob<0n)throw Error("negative law");norm+=prob;
    const y=Math.min(x,mask^x);bins.set(y,(bins.get(y)||0n)+prob);
    for(let j=0;j<n;j++)if((x>>j)&1){
     polys[j]+=prob;
     for(let k=j+1;k<n;k++)if((x>>k)&1)prs[j*n+k]+=prob;
    }
  }
  if(norm!==den||polys.some(v=>v*Q!==P*den))throw Error("single marginals");
  for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(prs[j*n+k]*Q*Q!==P*P*den)throw Error("pair marginals");
  for(const [y,v] of bins){let row=rows[Math.min(weight(y),n-weight(y))];if(v!==2n*H*factor*(row.L+row.R))throw Error("syndrome mass");}
 }
 // Exact overshoot bound: R0 <= M <= R0/(1-2p).
 if(R.val*D<R.nominal*R.den)throw Error("nominal lower bound");
 if(R.val*D*(Q-2n*P)>R.nominal*R.den*Q)throw Error("overshoot bound");
 return trials;
}
let count=0,trials=0;
for(let n=3;n<=15;n+=2)for(let q=2n;q<=15n;q++)for(let p=0n;2n*p<=q;p++){
  trials+=verify(n,p,q);count++;
}
const example=pair(5,3n,10n);
if(example.val*2000n!==447n*example.den||example.threshold!==1)throw Error("canonical example");
console.log({cases:count,feasibleVertices:trials,canonicalRisk:"447/2000"});
