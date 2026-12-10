
const P=10n**18n, M=512n, T=1024n, M2=M*M, E=1n<<20n, grid=1n<<18n, DS=8300n*28n*grid, DY=20000n*grid;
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
 const lo=[0n,0n,0n,0n],hi=[0n,0n,0n,0n];
 let prev;
 const W=P*P*M2,YW=W*DY;
 for(let i=0;i<nodes.length;i++){
  const [t,u,v,r]=nodes[i],[e,f]=el[i],[w,j]=yl[i];
  const l=e*W/((r+1n)*(j+1n)*v), h=ce(f*W,r*j*v);
  const bl=e*YW/((r+1n)*(j+1n)*w), bh=ce(f*YW,r*j*w);
  if(prev){
   const [a,a2,ph,pbh]=prev,dt=t-a, dt3=t*u-a*a2;
   lo[0]+=dt*l;hi[0]+=dt*ph;
   lo[1]+=dt3*l;hi[1]+=dt3*ph;
   lo[2]+=dt*bl;hi[2]+=dt*pbh;
   lo[3]+=dt3*bl;hi[3]+=dt3*pbh;
  }
  prev=[t,u,h,bh];
 }
 // For each unnormalized moment add an absolute tail at most 1e-14.
 // No tail is needed in lower endpoints.
 hi[0]+=10000n*M;hi[2]+=10000n*M;
 hi[1]+=10000n*3n*M**3n;hi[3]+=10000n*3n*M**3n;
 const ans=[1,2,3].map(i=>{const unit=i===2?1n:3n*M2;
   return [P*lo[i]/(unit*hi[0]),ce(P*hi[i],unit*lo[0])];
 });
 cache.set(key,ans);return ans;
}
const cache=new Map(),Q=[[28n*grid,8300n*grid,grid,DY/32n,0]];
let checked=0,leavesF=0,leavesJ=0,maxDepth=0,minJ=P;
while(Q.length){
 const [sl,sh,yl,yh,k]=Q.pop();checked++;if(checked>1800)throw Error('cell cap');maxDepth=Math.max(maxDepth,k);
 const [[,A],[,B]]=moment(sl,yl,cache);
 const [[a],[b],[J]]=moment(sh,yh,cache);
 const f=(s,y,a,b)=>a*(DS*DY*P*P+DS*y*b*b+DY*s*(P+a)**2n);
 const target=2n*DS*DY*P**3n;
 if(f(sh,yh,A,B)<target||f(sl,yl,a,b)>target){leavesF++;continue;}
 const diff=J*P**3n-A*B**3n;
 if(diff>0n){leavesJ++;const m=diff/P**3n;if(m<minJ)minJ=m;continue;}
 if(k>=20)throw Error("unresolved "+[sl,sh,yl,yh,k].join(","));
 if((sh-sl)*DY>(yh-yl)*DS){const m=(sl+sh)/2n;Q.push([sl,m,yl,yh,k+1],[m,sh,yl,yh,k+1]);}
 else{const m=(yl+yh)/2n;Q.push([sl,sh,yl,m,k+1],[sl,sh,m,yh,k+1]);}
}
console.log(JSON.stringify({nodes:nodes.length,checked,leavesF,leavesJ,maxDepth,corners:cache.size,minJ:minJ.toString()}));
