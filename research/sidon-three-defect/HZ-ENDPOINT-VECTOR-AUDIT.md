# HZ inverse saturation: exact endpoint-vector audit

Status: exact rational computation plus conditional written argument; no Lean certification, no unconditional endpoint-profile transfer, no improved Erdos #30 bound or novelty claim. Follow-up to 4a30d4fe2d0332cd8a0a436e536d4661b5c232e8.

## Pinned data and parameters

Source: Svyable/erdos-30 at 7a6e76d582aa4eb12bc9265c8654b1faea418239, research/hou-zhao-optimize/certs/cert_m128_L6_R8.json, blob efd32a07e0302cf66098d815a73afeb48afb1646. The definitions of the cover and a,b are in research/hou-zhao-optimize/README.md at that same commit.

Use M=128 for the kernel mesh (not the Sidon cardinality), L=6, R=8. Let f_ri=M p_ri, w_ri be the left endpoint weight on cell i, 0<=i<M. All rational values are taken from the pinned integer tables.

a = 132254557469390834319930999218688 / 100000000000000000000000000000000
b = 8603455307081380931149379697264388 / 12800000000000000000000000000000000
a approximately 1.3225455746939083; b approximately 0.6721449458657329; gamma=sqrt(ab) approximately 0.9428373792481933.
sqrt(b/(2a)) approximately 0.5040935580438118.

## 1. The direct occupancy-overshoot test fails

Assume an endpoint cluster of at least (1/sqrt(2)-o(1)) N^(1/4) points of width o(H), H~sqrt(a/b) N^(3/4). Away from mesh-cell boundaries its contribution alone to sqrt(N) u_r is asymptotically at least sqrt(b/(2a)) f_ri. Under saturation, sqrt(N)(P/||Q||^2) tends to 1. A strict excess over w_ri on a positive-width cell would force N^(1/4)V bounded away from zero. This is a sufficient test only.

Exact squared comparison gives

    2 a w_ri^2 > b f_ri^2

on ALL 1024 cells (8 kernels times 128). Thus the endpoint-mass-only overshoot test does not yield the desired contradiction. The minimum ratio w_ri/f_ri is at r=6 (one-based), i=0 (zero-based), and is approximately 0.5080143601315176. The resulting necessary upper bound on one endpoint atom under V-saturation, for this certificate, is approximately 0.7126066049785154 in N^(1/4) units. It exceeds 1/sqrt(2), not the other way round. This is not evidence of realizability, since the bulk contribution and simultaneous kernel constraints are not used.

## 2. A small conditional obstruction from B=P-k

The same certificate's exact endpoint cover is

    F(0)=sum_r lambda_r sum_i p_ri w_ri = 1+delta,
    delta = 99750079282427623252 / 100000000000000000000000000000000
          > 0.

This is a rationalization/cover slack of about 9.9750e-13, not a robust optimized positive constant.

For block-dilated kernels and step weights, the cover at offset x in the first cell is the linear interpolation of F(0), F(1) in x/(H/M); in particular it tends uniformly to F(0) for x=o(H) at fixed mesh. Reflection gives the same conclusion at the right endpoint. All other point covers are >=1 by feasibility. Hence if the combined endpoint clusters have >=(sqrt(2)-o(1))N^(1/4) marks at distances o(H) from the ends, then

    liminf N^(-1/4) B >= sqrt(2) delta > 0.

By the three-defect identity this contradicts exact HZ saturation c_N -> gamma on such a sequence. Quantitatively the conditional loss is about 1.411e-12, far smaller than gamma-2sqrt(2)/3 (about 2.834e-5). It cannot improve the registered bound. This argument is conditional on the endpoint concentration hypothesis; it neither proves that HZ-saturating sequences have it nor uses the cyclic-hole lower bound. It is sensitive to the particular rational certificate, unlike a robust structural defect mechanism.

## 3. Two specification guards

* Matched circumference and HZ extremality are not interchangeable. If v=N=m(m-1)+1 and |B|=m, then (m-sqrt(N))/N^(1/4)->0, not gamma>0. A same-circumference HZ-extremal set of size k=sqrt(N)+c N^(1/4)+o(N^(1/4)) with c>0 instead has P_B-Z_B=C(k,2)-(N-1)/2=(c+o(1))N^(3/4). The matched identity Z_B=P_B cannot be imported to it. Use the general balance and variance correction, or establish a precise map that preserves the relevant cardinalities and endpoint profile.
* The conditional endpoint-slack result does not transfer the Umaru inverse theorem to the HZ setting. This remains an open, separately specified obligation. Also, a uniform upper obstruction over cuts is a bound on max_t A_t^net, not min_t A_t^net; the earlier PIN's displayed min in the uniform-obstruction paragraph has the wrong quantifier (the later minimum-conflict target is different).

## 4. Reproducibility

The BigInt calculation was executed on the pinned JSON data. To replay with Node, save this code as a .cjs file and pass the pinned JSON path as the first argument. No external packages.

```js
const j=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
const m=BigInt(j.m),ld=BigInt(j.lambda_den),pd=BigInt(j.kernel_den),qd=BigInt(j.weight_den);
let an=0n,bn=0n,s=0n;
for(let r=0;r<j.R;r++){
  const l=BigInt(j.lambda[r]);
  an+=l*m*j.kernels[r].reduce((v,x)=>v+BigInt(x)**2n,0n);
  bn+=2n*l*j.weights[r].reduce((v,x)=>v+BigInt(x)**2n,0n);
  for(let i=0;i<j.m;i++)s+=l*BigInt(j.kernels[r][i])*BigInt(j.weights[r][i]);
}
const ad=ld*pd**2n,bd=m*ld*qd**2n;
bn-=BigInt(2*j.L-1)*bd;
let count=0,min=null;
for(let r=0;r<j.R;r++)for(let i=0;i<j.m;i++){
  const p=m*BigInt(j.kernels[r][i]),q=BigInt(j.weights[r][i]);
  const d=2n*an*bd*q*q*pd*pd-bn*ad*p*p*qd*qd;
  if(d<=0n)throw Error('overshoot comparison fails');
  count++;
  if(min===null||q*min.p<min.q*p)min={p,q,r:r+1,i};
}
const sd=ld*pd*qd, sn=s-sd;
if(sn<=0n)throw Error('endpoint cover is not strictly slack');
console.log({count,an:String(an),ad:String(ad),bn:String(bn),bd:String(bd),
  min:{r:min.r,i:min.i,p:String(min.p),q:String(min.q)},
  endpointSlackNumerator:String(sn),endpointSlackDenominator:String(sd)});
```

Observed: count=1024; min=(r=6,i=0,p=493914267520,q=250915540574); a,b and slack as above. Algebraic/asymptotic argument remains written only.

## Next target

Do not optimize the tiny rational slack. Seek a robust joint lower bound on the three defects from HZ-native endpoint/bulk constraints, with actual cardinality and circumference tracked. Certify the finite cyclic core independently; do not label this note or the Frobenius asymptotics Lean-certified.
