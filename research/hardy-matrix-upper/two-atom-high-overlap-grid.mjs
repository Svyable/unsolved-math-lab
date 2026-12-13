
const P=10n**18n, M=1536n, T=1024n, M2=M*M, E=1n<<20n, grid=1n<<18n, DS=8300n*28n*grid, DY=grid;
const ce=(a,b)=>(a+b-1n)/b;
function isqrt(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
const nodes=[];
for(let j=0n;j<=M*T;){nodes.push([j,j*j,M2+j*j,isqrt(P*P*(M2+j*j)/M2)]);let d=j/M,d2=1n;while(d>=2n){d/=2n;d2*=2n}j+=d2;}
if(nodes.at(-1)[0]!==M*T)throw Error("grid end");
const memoE=new Map();
function getE(s){
 if(memoE.has(s))return memoE.get(s);
 const D=2n*DS*M2, K=E*D;
 const vals=nodes.map(([,j2])=>{let n=s*j2;if(n>=60n*D)return [0n,1n];let l=P*(K-n)/K,u=ce(P*K,K+n);
  for(let i=0;i<20;i++){l=l*l/P;u=ce(u*u,P);}return [l,u];});
 if(memoE.size>=32)memoE.delete(memoE.keys().next().value);
 memoE.set(s,vals);return vals;
}
const memoY=new Map();
function getY(y){
 if(memoY.has(y))return memoY.get(y);
 const vals=nodes.map(([,j2])=>{const v=DY*M2+y*j2;return [v,isqrt(P*P*v/(DY*M2))];});
 if(memoY.size>=100)memoY.delete(memoY.keys().next().value);
 memoY.set(y,vals);return vals;
}
function moment(s,y,cache){
 let key=s+":"+y;if(cache.has(key))return cache.get(key);
 const el=getE(s), yl=getY(y);
 let i0=0n,ia=0n,ib=0n,prev;
 const W=P*P*M2,YW=W*DY;
 for(let i=0;i<nodes.length;i++){
  const [t,u,v,r]=nodes[i],[e,f]=el[i],[w,j]=yl[i];
  const l=e*W/((r+1n)*(j+1n)*v);
  const hi=ce(f*W,r*j*v),bhi=ce(f*YW,r*j*w);
  if(prev){
   const [a,a2,aHi,bHi]=prev, dt=t-a;
   i0+=dt*l;ia+=(t*u-a*a2)*aHi;ib+=dt*bHi;
  }
  prev=[t,u,hi,bhi];
 }
 ia+=1000n*3n*M**3n;ib+=1000n*M;
 const x=[ce(P*ia,3n*M2*i0),ce(P*ib,i0)];cache.set(key,x);return x;
}
const cache=new Map(),Q=[[28n*grid,8300n*grid,15n*grid/32n,grid,0]];
let checked=0,leaves=0,maxDepth=0,minMargin=P;
while(Q.length){
 const [sl,sh,yl,yh,k]=Q.pop();checked++;maxDepth=Math.max(maxDepth,k);
 const [a,b]=moment(sl,yl,cache), ap=P+a;
 const up=a*(DS*DY*P*P+DS*yh*b*b+DY*sh*ap*ap);
 const tgt=2n*DS*DY*P**3n;
 if(up<tgt){leaves++;const margin=(tgt-up)/(DS*DY*P*P);if(margin<minMargin)minMargin=margin;continue;}
 if(k>=22){throw Error("unresolved "+[sl,sh,yl,yh,k].join(","));}
 if((sh-sl)*7n*DY>(yh-yl)*DS){const m=(sl+sh)/2n;Q.push([sl,m,yl,yh,k+1],[m,sh,yl,yh,k+1]);}
 else{const m=(yl+yh)/2n;Q.push([sl,sh,yl,m,k+1],[sl,sh,m,yh,k+1]);}
}
console.log({nodes:nodes.length,checked,leaves,maxDepth,corners:cache.size,minimumMarginFixed:minMargin.toString()});
