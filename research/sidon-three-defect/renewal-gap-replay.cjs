// Node.js; pass pinned cert_m128_L6_R8.json as argv[2].
const j=JSON.parse(require("fs").readFileSync(process.argv[2],"utf8")),m=j.m,L=j.L;
const lambda=j.lambda.map(x=>x/j.lambda_den),p=j.kernels.map(k=>k.map(x=>x/j.kernel_den)),w=j.weights.map(k=>k.map(x=>x/j.weight_den)),sum=a=>a.reduce((x,y)=>x+y,0);
const ld=BigInt(j.lambda_den),kd=BigInt(j.kernel_den),wd=BigInt(j.weight_den),mm=BigInt(m);
const an=mm*j.kernels.reduce((s,k,i)=>s+BigInt(j.lambda[i])*k.reduce((v,x)=>v+BigInt(x)**2n,0n),0n),ad=ld*kd**2n,bd=mm*ld*wd**2n,bn=bd+2n*j.weights.reduce((s,k,i)=>s+BigInt(j.lambda[i])*k.reduce((v,x)=>v+BigInt(x)**2n-wd**2n,0n),0n);
const a=m*sum(p.map((k,i)=>lambda[i]*sum(k.map(x=>x*x)))),b=1+2/m*sum(w.map((k,i)=>lambda[i]*sum(k.map(x=>x*x-1)))),scale=Math.sqrt(a/b),rho=Math.sqrt(2)/scale,gamma=Math.sqrt(a*b),gap=gamma-2*Math.sqrt(2)/3;
console.log({an:String(an),ad:String(ad),bn:String(bn),bd:String(bd),a,b,scale,rho,gamma,gap});
function U(t){if(t<0)return 0;let s=0,f=1;for(let k=0;k<=Math.floor(t);k++){if(k)f*=k;s+=(k%2?-1:1)*Math.exp(t-k)*(t-k)**k/f}return s}
const nodes=[-.8611363115940526,-.3399810435848563,.3399810435848563,.8611363115940526],weights=[.3478548451374538,.6521451548625461,.6521451548625461,.3478548451374538];
function quad(f,pts){let s=0;pts=pts.sort((a,b)=>a-b);for(let i=1;i<pts.length;i++){let x=(pts[i]+pts[i-1])/2,h=(pts[i]-pts[i-1])/2;if(h<1e-14)continue;for(let k=0;k<4;k++)s+=h*weights[k]*f(x+h*nodes[k]);}return s}
function gvals(x){let us=Array.from({length:m+1},(_,i)=>U((x-i/m)/rho));return p.map(k=>m*rho/2*sum(k.map((z,i)=>z*(us[i]-us[i+1]))))}
for(let end of [4,6,8,10,12]){let pts=[0,end];for(let k=0;k*rho<end;k++)for(let i=0;i<=m;i++){let x=k*rho+i/m;if(x>0&&x<end)pts.push(x)}for(let i=1;i<end*m;i++)pts.push(i/m);let J=quad(x=>sum(gvals(x).map((g,r)=>lambda[r]*(g-1)**2)),pts),E=quad(x=>sum(gvals(x).map((g,r)=>lambda[r]*(g-(w[r][Math.floor(x*m)]??1))**2)),pts);console.log({end,J,E,Jtarget:0.5-2*rho/3+a*rho*rho/4,penalty:scale*(J+(b-1)/2),gap})}
