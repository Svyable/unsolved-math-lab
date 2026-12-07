// node minimax-repetition.mjs
const must = b => { if (!b) throw Error("certificate failed"); };
const wt = x => x ? 1 + wt(x & (x-1)) : 0;
const sum = xs => xs.reduce((a,b) => a+b,0n);
const min = (a,b) => a < b ? a : b;
const max = (a,b) => a > b ? a : b;
const choose = (n,r) => {
 let a=1n;
 for(let j=1;j<=r;j++) a=a*BigInt(n-j+1)/BigInt(j);
 return a;
};
let checked=0, hedged=0, breakpoints=0;
for (let n=3;n<=11;n+=2) for(let den=1n;den<=24n;den++) for(let p=0n;2n*p<=den;p++){
 const q=den-p, N=BigInt(n), r=(n-1)/2, all=(1<<n)-1;
 const T=2n*den**N, base=k=>2n*p**BigInt(k)*q**BigInt(n-k);
 const lo=-base(n), hi=base(n-1);
 const pair=[];
 for(let x=0;x<=all;x++)if(wt(x)<=r){
   const w=wt(x), y=all^x;
   const c=(n-w)%2 ? -1n : 1n, a=base(w), b=base(wt(y));
   pair.push({a,b,c,w});
 }
 const endpoints=[lo,hi], cuts=new Set(endpoints);
 for(const {a,b,c} of pair){
   const t=(b-a)*c/2n;
   if(lo<=t&&t<=hi)cuts.add(t);
   for(const z of endpoints){
     must(a+c*z>=0n&&b-c*z>=0n);
     must((a+c*z)+(b-c*z)===a+b);
   }
 }
 must(sum(pair.map(({a,b})=>a+b))===T);
 const risk=t=>sum(pair.map(({a,b,c})=>min(a+c*t,b-c*t)));
 const nominal=sum(pair.map(({b})=>b));
 const A=choose(n-1,r), B=choose(n,r), h=(base(r)-base(r+1))/2n;
 const U=r%2 ? -lo : hi;
 const predicted=nominal+A*min(U,h);
 let maximum=0n;
 for(const t of cuts){maximum=max(maximum,risk(t));breakpoints++;}
 must(maximum===predicted);
 const D=2n*B, flip=h<U ? A : 0n;
 let worst=0n;
 for(const z of endpoints){
   const robust=sum(pair.map(({a,b,c,w})=>D*(b-c*z)+(w===r?flip*((a+c*z)-(b-c*z)):0n)));
   worst=max(worst,robust);
 }
 must(worst===D*predicted);
 if(h<U)hedged++;
 if(n===3&&p===9n&&den===20n){
   must(predicted*20n===9n*T);
   must((nominal+A*U)*10000n===6075n*T);
   must(risk(-U)*1000n===135n*T);
 }
 checked++;
}
console.log({checked,hedged,breakpoints});
