// Exact rational covering certificate for the gamma-envelope stable-rank theorem.
const Q=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c];
const cmp=([a,b],[c,d])=>a*d-c*b;
const mn=(a,b)=>cmp(a,b)<0n?a:b, mx=(a,b)=>cmp(a,b)>0n?a:b;
const sq=a=>mul(a,a), twoM=x=>add(Q(1),mul(Q(2),x));
function check(ml,mh,ql,qh,r,n12=false){
 const a=add(add(Q(1),mul(Q(4),add(mh,qh))),mul(Q(4),add(sq(mh),add(mul(mh,qh),sq(qh)))));
 const b=mx(sq(twoM(ql)),div(mul(ml,sq(twoM(ml))),r));
 const loss=sq(div(a,b));
 const bonus=n12?div(mul(Q(8),mx(Q(0),sub(Q(1),mul(Q(11),mh)))),sq(twoM(mh))):Q(0);
 const comparison=mul(sub(loss,bonus),add(Q(1),add(mh,qh)));
 if(cmp(comparison,Q(2))>=0n)throw Error("uncovered cell");
 return comparison;
}
function cover(R,dim,K){
 const r=Q(1,R),cap=Q(1,dim);let worst=Q(0),boxes=0;
 for(let i=0;i<K;i++)for(let j=0;j<=i;j++){
  const ml=Q(i,R*K),mh=Q(i+1,R*K),ql=Q(j,R*K),qh=mn(Q(j+1,R*K),cap);
  if(cmp(ql,qh)>0n)continue;
  worst=mx(worst,check(ml,mh,ql,qh,r));boxes++;
 }
 return {boxes,worstMilliFloor:Number(worst[0]*1000n/worst[1])};
}
function dim12(K){
 const q=Q(1,12),r=Q(1,11),h=div(sub(r,q),Q(K));let worst=Q(0);
 for(let i=0;i<K;i++){
  const ml=add(q,mul(Q(i),h)),mh=add(ml,h);
  worst=mx(worst,check(ml,mh,q,q,r,true));
 }return {boxes:K,worstMilliFloor:Number(worst[0]*1000n/worst[1])};
}
const a=cover(11,13,256),b=dim12(128),c=cover(10,28,128);
if(a.worstMilliFloor!==1994||b.worstMilliFloor!==1927||c.worstMilliFloor!==1992)throw Error("changed replay");
console.log(JSON.stringify({stable11large:a,dim12:b,stable10large:c}));
