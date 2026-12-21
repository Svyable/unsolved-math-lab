// Exact right-angled Coxeter representation checks.
const Z=[0,0], O=[1,0], F=[0,1], I=[-1,1], add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-a,-b], mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d], sum=v=>v.reduce(add,Z);
const dot=(x,y)=>sum(x.map((a,i)=>mul(a,y[i]))), qmul=(x,y)=>[[1,-2,-3,-4],[2,1,4,-3],[3,-4,1,2],[4,3,-2,1]].map(row=>sum(row.map((k,i)=>mul(x[i],k>0?y[k-1]:neg(y[-k-1])))).map(a=>a/2));
const p=[F,I,O,Z], qs=[[[2,0],Z,Z,Z],[F,O,Z,I],[F,O,Z,neg(I)],[F,Z,I,neg(O)],[F,neg(I),O,Z],[F,Z,I,O],[Z,Z,Z,[2,0]]]; qs.push(...qs.slice(1,6).map(q=>qmul(qs[6],q)));
const coords=[],colors=[],extra=[5,1,4,0,1,0];
for(let i=0;i<12;i++){let q=qs[i];for(let k=0;k<10;k++){let s=1-k%2; coords.push(q); colors.push(1<<(s+(i>=6?2:0)) ^ (extra[i%6]&1?16<<s:0) ^ (extra[i%6]&4?64:0));q=qmul(q,p);}}
const adj=coords.map(q=>new Set(coords.flatMap((r,j)=>String(dot(q,r))==="0,2"?[j]:[])));
const check=(x,m)=>{if(!x)throw Error(m)};
const n=coords.length;
const reflect=(i,v)=>{
 let a=v[i];
 for(let j=0;j<n;j++)if(j!==i&&!adj[i].has(j))a-=v[j];
 const w=v.slice();w[i]-=2*a;return w;
};
const basis=k=>Array.from({length:n},(_,i)=>+(i===k));
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
let involutions=0, commuting=0, noncommuting=0;
for(let i=0;i<n;i++)for(let k=0;k<n;k++){
 const v=basis(k),w=reflect(i,v);
 check(eq(reflect(i,w),v)&&w.every((x,j)=>(x-v[j])%2===0),"order and mod 2");
 involutions++;
}
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 const ok=k=>{const v=basis(k);return eq(reflect(i,reflect(j,v)),reflect(j,reflect(i,v)));};
 if(adj[i].has(j)){for(let k=0;k<n;k++)check(ok(k),"Coxeter commuting pair");commuting++;}
 else{check(!ok(i),"noncommuting pair witness");noncommuting++;}
}
check(n===120&&commuting===720&&noncommuting===6420,"120-cell pair census");
const i=0,j=Array.from({length:n},(_,k)=>k).find(k=>k!==i&&!adj[i].has(k));
for(let k=0;k<=12;k++){
 let v=basis(i);
 for(let u=0;u<2**k;u++)v=reflect(i,reflect(j,v));
 check(v[i]===1+2**(k+1)&&v[j]===2**(k+1),"congruence-depth witness");
}
function fib(n){
 const d=2*n,piv=new Map();
 for(let i=0;i<d;i++){
  let row=[i,(i+1)%d,(i+2)%d].reduce((r,j)=>r^(1n<<BigInt(j)),0n);
  while(row){const h=row.toString(2).length-1;if(piv.has(h))row^=piv.get(h);else{piv.set(h,row);break;}}
 }
 return d-piv.size;
}
const fibonacci=Object.fromEntries([4,5,6,8,12].map(n=>[n,fib(n)]));
check(JSON.stringify(fibonacci)==='{"4":0,"5":0,"6":2,"8":0,"12":2}',"Fibonacci mod-2 ranks");
console.log({involutions,commuting,noncommuting,depths:13,fibonacci});
