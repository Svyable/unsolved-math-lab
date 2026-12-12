
const Q=10n**30n;
function floor(n,d){if(d<0n)return floor(-n,-d);let q=n/d;return n%d<0n?q-1n:q;}
const ceil=(a,b)=>-floor(-a,b), z=n=>[BigInt(n)*Q,BigInt(n)*Q];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[1],a[1]-b[0]];
function mul(a,b){let p=a.flatMap(u=>b.map(v=>u*v)).sort((x,y)=>x<y?-1:x>y?1:0);return [floor(p[0],Q),ceil(p[3],Q)];}
function div(a,b){if(b[0]<=0n)throw Error("nonpositive denominator");const low=a.flatMap(u=>b.map(v=>floor(u*Q,v))),high=a.flatMap(u=>b.map(v=>ceil(u*Q,v)));return [low.reduce((x,y)=>x<y?x:y),high.reduce((x,y)=>x>y?x:y)];}
const sq=a=>mul(a,a), cube=a=>mul(sq(a),a), half=a=>div(a,z(2)), neg=a=>sub(z(0),a), twice=a=>mul(z(2),a);
const dec=(l,h)=>[l*10n**21n,h*10n**21n];
const a=dec(1210610170n,1210610230n), b=dec(1235944980n,1235945040n);
const one=z(1),w=sub(add(one,a),b), q=add(one,a);
const y=div(w,mul(a,cube(b)));
const s=div(sub(mul(sub(z(3),a),b),q),mul(mul(a,b),sq(q)));
const S=div(z(2),a);
const j=div(sub(b,one),sub(one,y)), U=div(w,y), m=sub(div(sub(b,a),s),a);
const K=div(sub(sub(b,mul(s,U)),j),mul(z(3),y));
const as=neg(half(sub(m,sq(a)))), bs=neg(half(sub(U,mul(a,b))));
const ay=neg(half(sub(div(sub(a,j),y),mul(a,j))));
const by=neg(half(sub(mul(z(3),K),mul(b,j))));
const Ss=add(add(twice(mul(mul(y,b),bs)),sq(q)),twice(mul(mul(s,q),as)));
const Sy=add(add(sq(b),twice(mul(mul(y,b),by))),twice(mul(mul(s,q),ay)));
const Fs=neg(add(mul(as,S),mul(a,Ss))), Fy=neg(add(mul(ay,S),mul(a,Sy)));
const ra=sub(mul(y,cube(b)),one), rb=add(mul(mul(mul(z(3),y),a),sq(b)),one);
const Rs=add(mul(ra,as),mul(rb,bs)), Ry=add(mul(a,cube(b)),add(mul(ra,ay),mul(rb,by)));
const det=sub(mul(Fs,Ry),mul(Fy,Rs));
if(!(y[0]>0n&&y[1]<Q&&s[0]>0n&&det[0]>Q/100n))throw Error("certificate");
for(const [name,x] of Object.entries({y,s,det}))console.log(name,x.map(u=>Number(u)/Number(Q)));
