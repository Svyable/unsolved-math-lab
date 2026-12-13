// Floating-point cross-check only; the writeup proves the limit independently.
function midpoint(f,a,b,n=40000){let s=0,h=(b-a)/n;for(let i=0;i<n;i++)s+=f(a+(i+.5)*h);return s*h;}
function test(h,atomic){
 const b=1-h, cut=35;
 const fn=(u,j)=>{const t=Math.sinh(u), D=atomic?(1+2*h*t*t)**(-.5):Math.exp(-h*t*t);
 const P=D/Math.sqrt(1+2*b*t*t);
 if(j===0)return Math.cosh(u)*P*Math.sqrt(b)/(1+2*b*t*t);
 return Math.cosh(u)*P*Math.sqrt(h)/(atomic?(1+2*h*t*t):1);};
 const g=[0,1].map(i=>midpoint(u=>fn(u,i),0,cut)*2/Math.sqrt(Math.PI));
 return (g[0]**2+g[1]**2)**2+2*g[0]**4+(atomic?2*g[1]**4:0);
}
const c=Math.sqrt(2/Math.PI);
const k=c**5*midpoint(z=>z*z*Math.log(z*z)*Math.exp(-z*z/2),0,12);
let last=Infinity;
for(const h of [1e-3,1e-4,1e-5,1e-6]){
 const q=(test(h,false)-test(h,true))/(h*Math.log(1/h)),err=Math.abs(q-k);
 if(!(q>0&&err<last))throw Error("signed convergence check");
 last=err;
 console.log({h,scaledDifference:q,limit:k,error:err});
}
if(last>.06)throw Error("boundary check missed expected range");
