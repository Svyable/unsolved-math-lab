# HZ multi-cell reduction and rational feasible obstruction

Status: written reduction plus exact rational witness checks; no Lean certification, no improved bound, no novelty claim. Follow-up to PR #38, inspected head 2edf8b623aa0c597acee13d65eaa1b71dec010a3. This is a barrier for a specific convex relaxation, not a feasible Sidon set. The two first-cell penalty notes already obtain strict nonattainment of the fixed certificate; this note tests the next proposed multi-cell strategy rather than repeat those proofs.

## 1. Exact finite transfer, then asymptotic reduction

Fix the pinned m=128,L=6,R=8 HZ certificate, K=Lm=768, gamma=sqrt(ab), tau=sqrt(a/b)/m. Consider a subsequence of actual ordinary Sidon sets A in [0,N-1] with |A|=sqrt(N)+(c+o(1))N^(1/4), and H=mt, t integer, t/N^(3/4)->tau. For potentially extremal sequences c>=c0=2sqrt(2)/3 suffices. Use the projection/cover notation in README.md and HZ-FIRST-CELL-INVERSE.md.

For a mark at left distance kt+d (0<=d<t), deposit weight 1-d/t in cell k and d/t in cell k+1. Sum the deposits for all marks, divide by tau N^(1/4), and call the resulting nonnegative vector x^L. Do the same at the right using reflected A, obtaining x^R. Restrict to indices 0..K-1. The averages of sqrt(N)u_r on left cells converge, along any convergent vector subsequence, to (p_r*x^L)_i. Indeed, averaging over j=it..(i+1)t-1, the kernel indices contributed by this mark are i-k and i-k-1 with exactly those two weights. Here sqrt(N)/t times tau N^(1/4) tends to 1. Analogously for the reflected right cells. The block kernel convention is the one in HZ-FIRST-CELL-INVERSE.md. Set x=(x^L+x^R)/2. By Jensen applied first within cells and then to the two ends, using sqrt(N)P/M->1:

    liminf N^(1/4)V/2 >= Phi(x)
    Phi(x)=tau sum_r lambda_r sum_(i<K) ((p_r*x)_i-w_ri)^2.

Only left/right boundary cells are used; their supports are disjoint for large N. A bound on V at the boundary cannot be inferred to bound the bulk contribution above.

For the cover F_i=sum_r lambda_r sum_j p_rj w_r,i+j (w=1 past K), the block-dilated cover at distance kt+d is precisely (1-d/t)F_k+(d/t)F_(k+1); outside boundary strips it is 1. This is the same deposit system. Thus

    lim N^(-1/4)B = Psi(x)=2tau sum_(i<K) x_i(F_i-1).

The right boundary reflection is valid for the symmetric kernels. F_K=1, so discarded deposits at index K contribute zero. This is exact in the limiting reduction and does not discard positive cover slack.

For J=1..K let S_J x be the causal sum of J consecutive coordinates, negative indices zero. For window length h=Jt the average boxcar occupancy, normalized by N^(1/4), is tau S_J x on a cell. The mean tends after this normalization to Jtau. The centered linear window-energy upper bound U_h in HZ-QUANTITATIVE-FIRST-CELL.md gives U_h/N^(5/4)-> beta+beta^3-2c beta^2 where beta=Jtau. Jensen and reflection, on the first K cells at each end (disjoint as N grows), give

    2 tau^3 ||S_J x-J||_2^2 <= Jtau + (Jtau)^3 - 2c(Jtau)^2,
    ||S_J x-J||_2^2 <= J/(2tau^2)+J^3/2-c J^2/tau.

The J=1 bound also supplies boundedness of the original left/right vectors before averaging, so subsequential compactness in these finitely many coordinates is legitimate. These are necessary conditions, not sufficient for realizability. At c>=c0 the right hand side can be weakened to its value at c0.

Thus to improve the registered coefficient using ONLY these inequalities and nonnegativity of the missing-difference defect D, it would suffice to prove that every feasible x at c0 has Phi(x)+Psi(x)>gamma-c0. This finite convex QCQP is an explicit reduction, in the right direction.

## 2. A rational witness kills this relaxation as a standalone improvement route

Use a numerical candidate motivated by the uniform-renewal profile (not assuming this profile is realized by Sidon sets). Write U(s)=sum_(j=0..floor(s)) (-1)^j exp(s-j)(s-j)^j/j!. Generate cumulative cell averages G_i by the 64-point midpoint rule for U((i+phase)tau/sqrt(2))/sqrt(2) and choose x_i=(G_i-G_(i-1))/tau, G_-1=0; round each coordinate to a multiple of 10^-6. The analytic validity of the formula for U and the accuracy of the midpoint rule are NOT needed for the certificate: they are only a deterministic way to propose rational numbers. Every subsequent inequality is exact for the rounded vector. No claim of a true renewal measure or a realizable Sidon set is needed.

Pinned source: https://github.com/Svyable/erdos-30/blob/7a6e76d582aa4eb12bc9265c8654b1faea418239/research/hou-zhao-optimize/certs/cert_m128_L6_R8.json (blob efd32a07e0302cf66098d815a73afeb48afb1646).

All 768 coordinates nonnegative. All 768 window inequalities pass with rational lower bounds on their RHS, including at c=c0. Exact comparisons certify

    Phi(x) < 15/10^6,
    Psi(x) < 7/10^6,
    gamma-c0 > 27/10^6.

Approximate conservative upper values: Phi 0.000014635242417, Psi 0.000006628298857, sum 0.000021263541274. Largest window ratio (using the conservative rational RHS) ~0.999989800013362 at J=1. The first 12 integer numerators of x at denominator 10^6 are 64774622,503892,507812,511762,515743,519755,523799,527873,531980,536118,540289,544492; last four are all 1000004. Minimum numerator 503892.

Consequently the minimum of this relaxation is BELOW the gap that must be paid to improve the registered coefficient. Even allowing the three-defect identity and assigning the remaining slack to an unrestricted nonnegative D or excess V does not rule out c0. This does not refute inverse rigidity for actual Sidon sets, the first-cell nonattainment result, a stronger continuous constraint, or the registered bound itself. It specifically kills any proof that claims the above finite relaxation alone forces a sufficiently large lower bound. It is not a lower bound on the true optimal Sidon coefficient.

## 3. Next reductions (spec-first)

A. Phase-resolved transfer: retain the fractional-offset population rather than averaging it away. For integer t and offset d, define x_i(d) from marks in the current cell up to d and previous cell after d, with the same normalization. Then the scaled convolution on each phase is p_r*x(d), not merely its average; all channels share that phase vector. The exact Jensen loss is an additional nonnegative within-cell variance, and consecutive phase increments satisfy x_i(d+1)-x_i(d)=mass_i(d+1)-mass_(i-1)(d+1). In the continuum these are coupled through one nonnegative measure. Derive the full-phase analogue of the QCQP, including windows at non-mesh lengths, before testing it against the target.

B. Shared missing-difference measure: each boxcar energy upper bound currently discards the weighted short-hole term, and HZ D has not been coupled to it. For every window h, retain the exact deficit 2 sum_(d<h,d missing)(h-d) in U_h. All h share the SAME missing set. The HZ autocorrelation is a piecewise-linear interpolation of its mesh-lag values under block dilation, so a finite signed combination of the same triangular weights recovers the HZ missing-difference functional on that grid. Pin exact coefficients and endpoint conventions. To force a useful lower penalty, one needs a constraint that forces positive short-hole mass or accounts for bulk residual energy; merely adding a free nonnegative hole measure still admits a zero measure in the endpoint relaxation. Do not confuse the matched-modulus cyclic count with short integer holes.

C. Bulk compatibility: the endpoint constraints only charge first/last K cells. The full variance identity at each scale also includes the bulk. Use the exact convolution commutation between the HZ channels and boxcars, or a certified filter/frame inequality, to relate residual bulk boxcar energy to the HZ projection residual. Together with the common hole measure this can exclude unphysical allocations of the residual variance. This is a concrete missing lemma, not an established inequality of the required strength. No broader search over certificates or Frobenius parameters is needed at this stage.

## 4. Replay

Save the following as audit.cjs and run node audit.cjs path/to/pinned/cert_m128_L6_R8.json. Executed on fetched pinned arrays with BigInt cross-products. Approximate generation proposes the vector only; all assertions after generation, including the target gap, are rational exact. No Lean build or external search.

```js
const j=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
const m=BigInt(j.m),K=j.m*j.L,ld=BigInt(j.lambda_den),pd=BigInt(j.kernel_den),wd=BigInt(j.weight_den),l=j.lambda.map(BigInt),p=j.kernels.map(a=>a.map(BigInt)),w=j.weights.map(a=>a.map(BigInt));
const A=m*l.reduce((s,z,r)=>s+z*p[r].reduce((s,v)=>s+v*v,0n),0n),Ad=ld*pd*pd,Bd=m*ld*wd*wd,B=Bd+2n*l.reduce((s,z,r)=>s+z*w[r].reduce((s,v)=>s+v*v-wd*wd,0n),0n);
const td=10n**12n,tl=10958822305n,th=10958822306n,cu=942809041583n,cd=td,xd=10n**6n;
function check(ok,msg){if(!ok)throw Error(msg)}
check(tl*tl*m*m*Ad*B < td*td*A*Bd && td*td*A*Bd < th*th*m*m*Ad*B,"tau bracket");
check(9n*cu*cu>8n*cd*cd,"c bracket");
check(A*B*cd*cd > Ad*Bd*(cu+27000000n)**2n,"target bracket");
const tau=Math.sqrt(Number(A)/Number(Ad)/(Number(B)/Number(Bd)))/Number(m);
function U(t){let s=0,f=1;for(let a=0;a<=Math.floor(t);a++){if(a)f*=a;s+=(a%2?-1:1)*Math.exp(t-a)*Math.pow(t-a,a)/f;}return s}
let X=[],prev=0;for(let i=0;i<K;i++){let z=0;for(let k=0;k<64;k++)z+=U((i+(k+.5)/64)*tau/Math.SQRT2)/Math.SQRT2/64;X.push(BigInt(Math.round((z-prev)/tau*Number(xd))));prev=z}
check(X.every(x=>x>=0n),"nonnegative");
let worst={ratio:0};for(let J=1;J<=K;J++){let E=0n,acc=0n,Jb=BigInt(J);for(let i=0;i<K;i++){acc+=X[i]-(i>=J?X[i-J]:0n);E+=(acc-Jb*xd)**2n;}
let den=2n*th*th*cd*tl,un=Jb*td*td*cd*tl+Jb**3n*th*th*cd*tl-2n*th*th*cu*Jb*Jb*td;
check(E*den<un*xd*xd,"window "+J);
let ratio=Number(E*den)/Number(un*xd*xd);if(ratio>worst.ratio)worst={J,ratio};}
let vn=0n,bn=0n,coverden=ld*pd*wd;for(let i=0;i<K;i++){let cover=0n;for(let r=0;r<l.length;r++){let a=-w[r][i]*pd*xd;for(let h=0;h<Math.min(Number(m),i+1);h++)a+=p[r][h]*X[i-h]*wd;vn+=l[r]*a*a;for(let h=0;h<Number(m);h++)cover+=l[r]*p[r][h]*(i+h<K?w[r][i+h]:wd);}check(cover>=coverden,"cover");bn+=X[i]*(cover-coverden)}
let vnum=th*vn,vden=td*ld*(pd*wd*xd)**2n,bnum=2n*th*bn,bden=td*xd*coverden;
check(vnum*1000000n<15n*vden&&bnum*1000000n<7n*bden,"penalty");
console.log({K,worst,tau,nonnegative:true,min:String(X.reduce((a,b)=>a<b?a:b)),Vupper:Number(vnum)/Number(vden),Bupper:Number(bnum)/Number(bden),total:Number(vnum)/Number(vden)+Number(bnum)/Number(bden),first:X.slice(0,12).map(String),last:X.slice(-4).map(String)});
```
