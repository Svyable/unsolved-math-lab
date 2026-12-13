// Exact BigInt replay for HARDY-SLANTED-STRIP.md. Witness selection does not enter any sign bound.
const Q = 1n << BigInt(process.argv[2] ?? '256');
const fl=(x,y)=>y<0n?fl(-x,-y):x>=0n?x/y:-((-x+y-1n)/y);
const ce=(x,y)=>-fl(-x,y);
const int=k=>{let x=BigInt(k)*Q;return [x,x];};
const rat=(p,s)=>[fl(BigInt(p)*Q,BigInt(s)),ce(BigInt(p)*Q,BigInt(s))];
const ad=(x,y)=>[x[0]+y[0],x[1]+y[1]];
const ng=x=>[-x[1],-x[0]];
const su=(x,y)=>ad(x,ng(y));
const hull=arr=>arr.reduce(([l,h],[a,b])=>[a<l?a:l,b>h?b:h]);
const mu=(x,y)=>{let a=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];let [l,h]=hull(a.map(v=>[v,v]));return [fl(l,Q),ce(h,Q)];};
const dv=(x,y)=>{if(y[0]<=0n&&y[1]>=0n)throw RangeError("zero interval");return hull(x.flatMap(a=>y.map(b=>[fl(a*Q,b),ce(a*Q,b)])));};
const sq=x=>{let a=x[0]*x[0],b=x[1]*x[1];return [x[0]<=0n&&x[1]>=0n?0n:fl(a<b?a:b,Q),ce(a>b?a:b,Q)];};
const mul=(k,x)=>mu(int(k),x);
const one=int(1);
const z0=int(0),di=x=>[x,z0,z0,z0,z0,z0];
const plus=(A,B)=>A.map((x,i)=>ad(x,B[i]));
const sub=(A,B)=>A.map((x,i)=>su(x,B[i]));
const prod=(A,B)=>[mu(A[0],B[0]),ad(mu(A[0],B[1]),mu(A[1],B[0])),ad(mu(A[0],B[2]),mu(A[2],B[0])),ad(ad(mu(A[0],B[3]),mu(A[3],B[0])),mu(A[1],B[1])),ad(ad(mu(A[0],B[4]),mu(A[4],B[0])),ad(mu(A[1],B[2]),mu(A[2],B[1]))),ad(ad(mu(A[0],B[5]),mu(A[5],B[0])),mu(A[2],B[2]))];
const quo=(A,B)=>{const q=[dv(A[0],B[0])];for(let i=1;i<6;i++){const p=prod([...q,...Array(6-q.length).fill(z0)],B);q.push(dv(su(A[i],p[i]),B[0]));}return q;};
const times=(k,A)=>A.map(x=>mul(k,x));
const I=k=>di(int(k));
function jets(a,B,N=12){
const n=I(1),v=sub(plus(n,a),B),u=plus(n,a);
const y=quo(v,prod(a,prod(B,prod(B,B))));
const s=quo(sub(prod(sub(I(3),a),B),u),prod(prod(a,B),prod(u,u)));
const j=quo(sub(B,n),sub(n,y)),R=sub(n,prod(y,j)),S=sub(n,quo(sub(R,prod(s,a)),I(3)));
const x1=quo(sub(R,S),sub(n,y)),x0=sub(R,x1),x2=quo(sub(sub(n,x0),prod(plus(n,y),x1)),y);
const ss=prod(s,s),t=[x0,prod(s,x1),quo(prod(ss,x2),I(3))];
for(let k=0;t.length<=N;k++){
const A=sub(times(2*k-3,y),prod(s,plus(n,y))),C=sub(sub(times(2*k,plus(n,y)),I(2)),s);
t.push(quo(plus(plus(prod(times(2*k+3,A),t[k+2]),prod(prod(s,C),t[k+1])),prod(ss,t[k])),times((2*k+5)*(2*k+3),y)));
}
const H=[],G=[];
for(let k=0;k+2<t.length;k++){const K=2*k+3,D=sub(plus(plus(s,I(5)),times(3,y)),I(K));
const h=quo(sub(sub(prod(s,t[k]),prod(D,t[k+1])),times(K,t[k+2])),times(K,sub(n,y)));H.push(h);G.push(sub(sub(t[k+1],t[k+2]),h));}
return [H,G];
}
function applyVec(z,j,w,c){
let total=I(0);const C=c.map(v=>BigInt(v));
const a=Array(2*c.length).fill(0n);
for(let u=0;u<C.length;u++)for(let v=0;v<C.length;v++){a[u+v]+=C[u]*C[v];if(w)a[u+v+1]-=C[u]*C[v];}
for(let i=0;i<a.length;i++)if(a[i])total=plus(total,times(a[i],z[i+j]));
return total;
}
const wid=(X,d)=>[X[0]-d,X[1]+d],absup=X=>X[1]>-X[0]?X[1]:-X[0];



const K=1000000, box=(l,h)=>[rat(l,K)[0],rat(h,K)[1]],mid=([l,h])=>(l+h)/2n;

const opts=[[-1500,{"j":0,"w":1,"vec":[66295989,-12088659523,240700678401,-994438137623,1000000000000],"val":-108962900597.43431}],[-1000,{"j":0,"w":1,"vec":[105149976,-18965434392,350189333417,-1257513046074,1000000000000],"val":-234713942431.40213}],[-500,{"j":0,"w":1,"vec":[223134128,-39986401763,686023060598,-2065440521823,1000000000000],"val":-600611508752.9609}],[0,{"j":0,"w":0,"vec":[147294661,-26470637296,446743784196,-1427017093884,1000000000000],"val":-449876848460.6623}],[500,{"j":0,"w":0,"vec":[260304262,-46804899239,746083347308,-2075410755448,1000000000000],"val":-905392020573.0431}],[1000,{"j":0,"w":0,"vec":[951297653,-171565097400,2585724319831,-6062475413656,1000000000000],"val":-3625036434538.791}],[1500,{"j":0,"w":1,"vec":[-181239034,32882433234,-475373861424,1000000000000],"val":-847175977253.5648}],[2000,{"j":0,"w":1,"vec":[-195745546,35802407465,-501042009034,1000000000000],"val":-1124008189619.264}],[2500,{"j":0,"w":1,"vec":[-212096961,39162728177,-530782246125,1000000000000],"val":-1404660850147.0496}],[3000,{"j":0,"w":1,"vec":[-230775872,43075580522,-565629724555,1000000000000],"val":-1693556745474.8926}],[3500,{"j":0,"w":1,"vec":[-252443463,47694722323,-607003232297,1000000000000],"val":-1996606936660.8325}],[4000,{"j":0,"w":1,"vec":[-278030691,53236708843,-656901056700,1000000000000],"val":-2321970923827.7056}],[4500,{"j":0,"w":1,"vec":[-308891693,60016599771,-718230490310,1000000000000],"val":-2681335757979.838}],[5000,{"j":0,"w":1,"vec":[-347075278,68511156187,-795391015648,1000000000000],"val":-3092180197357.3994}],[5500,{"j":0,"w":1,"vec":[-395836229,79477853290,-895372560669,1000000000000],"val":-3582038884677.6675}],[6000,{"j":0,"w":1,"vec":[-460676107,94197148871,-1029991164434,1000000000000],"val":-4197183071783.9424}],[6500,{"j":0,"w":1,"vec":[-551686861,115018000965,-1220923041623,1000000000000],"val":-5022167464037.587}],[7000,{"j":0,"w":1,"vec":[-689601241,146766215686,-1512700887524,1000000000000],"val":-6230294237923.782}],[7500,{"j":0,"w":1,"vec":[-924838788,201177755976,-2013624675511,1000000000000],"val":-8242468272914.841}],[8000,{"j":0,"w":1,"vec":[-1420270173,316163690036,-3073539575732,1000000000000],"val":-12417503635120.7}],[8500,{"j":0,"w":1,"vec":[-3159835764,720754408130,-6805949532573,1000000000000],"val":-26962448180731.836}],[9000,{"j":0,"w":0,"vec":[-476511082,111995457136,-1135332593219,1000000000000],"val":-3956810840466.829}],[9500,{"j":0,"w":0,"vec":[-539075640,130156897971,-1290330992463,1000000000000],"val":-4366241950513.8623}],[10000,{"j":0,"w":0,"vec":[-623750115,154927061692,-1502194836784,1000000000000],"val":-4900964523438.585}],[10500,{"j":0,"w":0,"vec":[-745431894,190749011200,-1809150572661,1000000000000],"val":-5652121083101.391}],[11000,{"j":0,"w":0,"vec":[-936226854,247198323714,-2293582943841,1000000000000],"val":-6815454944998.869}],[11500,{"j":0,"w":0,"vec":[-1280387967,349403697186,-3171690119516,1000000000000],"val":-8903703820623.998}],[12000,{"j":0,"w":0,"vec":[-2092574622,591213633772,-5250910606863,1000000000000],"val":-13830247958297.59}]];const c={a:1580000,b:1890000}, U=box(-80,80);let max=null,no=[],used=new Set(),cnt=0;
for(let t=-1500;t<12000;t+=50){const T=box(t,t+50);
const ranked=opts.slice().sort((a,b)=>Math.abs(a[0]-t-25)-Math.abs(b[0]-t-25)).slice(0,3);let hit=false;
for(const [a,o] of ranked){const ev=(T,U)=>applyVec(jets([ad(box(c.a,c.a),T),one,z0,z0,z0,z0],[ad(su(box(c.b,c.b),T),U),int(-1),one,z0,z0,z0])[0],o.j,o.w,o.vec);
const tc=mid(T),uc=mid(U),v=[tc,tc],w=[uc,uc],x=absup(su(T,v)),y=absup(su(U,w));const J=ev(T,U),C=ev(v,w);
const hi=C[0][1]+ce(x*absup(C[1])+y*absup(C[2]),Q)+ce(x*x*absup(J[3])+x*y*absup(J[4])+y*y*absup(J[5]),Q*Q);
if(hi<0n){used.add(a);if(max===null||hi>max)max=hi;hit=true;break}}if(!hit)no.push(t);cnt++;}
if (cnt !== 270 || no.length || used.size !== 28 || max === null || max >= -12786087000n*Q) throw Error('Excluded strip certificate failed');
console.log(JSON.stringify({boxes:cnt,witnesses:used.size,strictUpper:-12786087000,passed:true}));