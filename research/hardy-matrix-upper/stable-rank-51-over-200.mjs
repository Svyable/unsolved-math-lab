// Exact rational stable-rank check at top share 51/200 and n >= 16.
// Exact rational covering certificate for the moment-refined stable-rank theorem.
const Q=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c];
const cmp=([a,b],[c,d])=>a*d-c*b;
const mn=(a,b)=>cmp(a,b)<0n?a:b, mx=(a,b)=>cmp(a,b)>0n?a:b;
const sq=a=>mul(a,a), twoM=x=>add(Q(1),mul(Q(2),x));
const cube=x=>mul(sq(x),x);
function poly(m,s){
 const a=mul(Q(24),m),b=mul(Q(32),sq(m)),c=mul(Q(16),cube(m));
 const d=mul(add(Q(8),add(mul(Q(64),m),mul(Q(32),sq(m)))),s);
 const e=mul(add(Q(32),mul(Q(48),m)),sq(s));
 return add(add(add(a,b),add(c,d)),add(e,mul(Q(32),cube(s))));
}
function verify(num,R,n){
 const r=Q(num,R),q=Q(1,n);
 const stack=[[0,0,1,0]];
 const counts={pruned:0,checked:0,maximumDepth:0};
 while(stack.length){
  const [i,j,k,l]=stack.pop();
  const ml=Q(num*i,R*k),mh=Q(num*(i+1),R*k),sl=Q(num*j,R*k),sh=mn(mh,Q(num*(j+1),R*k));
  const maxM=add(Q(1),mul(Q(4),mul(sh,add(Q(1),mh))));
  if(cmp(sl,sh)>0n||cmp(sq(ml),sh)>0n||cmp(mul(ml,sq(twoM(ml))),mul(r,maxM))>0n){
   counts.pruned++;continue;
  }
  const qu=mn(q,sh);
  let factor=mn(mh,add(sub(mh,sl),qu));
  if(cmp(sl,qu)>0n)factor=mn(factor,div(mul(sh,sub(mh,sl)),sub(sl,qu)));
  const L=sub(Q(1),add(sh,qu)),Rr=add(Q(1),add(sh,qu));
  if(cmp(mul(mul(factor,poly(mh,sh)),Rr),mul(L,sq(sq(twoM(sl)))))<=0n){
   counts.checked++;counts.maximumDepth=Math.max(counts.maximumDepth,l);continue;
  }
  if(l===15)throw Error(`Uncovered at ${R},${n},${i},${j},${k}`);
  for(const x of [0,1])for(const y of [0,1])stack.push([2*i+x,2*j+y,2*k,l+1]);
 }
 return counts;
}
console.log(JSON.stringify(verify(51,200,16)));
