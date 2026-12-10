# Quantitative first-cell inverse penalty

Status: written asymptotic argument, exact rational checks on pinned certificate data; not Lean-certified, not a new registered coefficient. Supplements the concurrently committed HZ-FIRST-CELL-INVERSE.md without overwriting it.

## Target and assumptions

Use the HZ three-defect identity in README.md and the first-cell convolution identities in HZ-FIRST-CELL-INVERSE.md. For actual linear Sidon sets of size k=sqrt(N)+c_N N^(1/4), with c_N=O(1), use H/N^(3/4)->h0=sqrt(a/b), H a multiple of mesh m=128, gamma=sqrt(ab), and f_r=m p_(r,0), w_r=w_(r,0). Write M=||Q||². The defect expansion gives B=O(N^(1/4)), hence sqrt(N)P/M->1. We derive an explicit lower bound for N^(1/4)V, independent of the tiny rationalization cover slack.

## Finite-scale endpoint budget

Restrict to c_N>=0.94, since other subsequences already lie below the target. Set alpha=71/100, t=1/100000, s=3/1000.

For all sufficiently large N along such a sequence, at least one endpoint strip of radius floor(t N^(3/4)) contains fewer than floor(alpha N^(1/4)) marks. Otherwise remove exactly floor(alpha N^(1/4)) marks from EACH strip; retained size k'=sqrt(N)+(c_N-2alpha+o(1))N^(1/4). All internal distances of both removed clusters are distinct and absent from the retained difference set. Apply the finite deletion inequality in BULK-CLUSTER-BUDGET.md with h=floor(s N^(3/4)), n=N:

    2 sum_(d in F) (1-d/h)_+ <= k'-1+h(1-k'^2/(N+h-1)).

Divide by sqrt(N). The left is at least (1-t/s)2alpha²+o(1). Expanding the right gives

    (1-t/s)2alpha² <= 1+s(s-2c_N+4alpha)+o(1)
                  <= 1+s(s-1.88+4alpha)+o(1).

The left constant is 1.004839333333..., the right 1.002889: contradiction. This proof is valid on subsequences, without assuming endpoint count limits.

## First-cell residual

On the deficient side, throughout that strip, the exact first-cell convolution gives sqrt(N)u_r <= f_r alpha/h0+o(1) uniformly (reflection at the right). The Q-coordinate is w_r because t<h0/m. The projected occupancy sqrt(N)(P/M)Q converges to w_r.

From the pinned certificate cert_m128_L6_R8.json (Svyable/erdos-30 at 7a6e76d582aa4eb12bc9265c8654b1faea418239, blob efd32a07e0302cf66098d815a73afeb48afb1646), all eight first-cell ratios satisfy w_r/f_r>127/250, and h0>561/400. Also A0=sum lambda_r f_r²>59/1000. Therefore

    w_r/f_r-alpha/h0 > 127/250 - 284/561 > 17/10000.

Sum squared residuals over at least t N^(3/4)+O(1) positions on the deficient side; divide occupancies by sqrt(N). It follows that

    liminf N^(1/4)V >= t A0 (17/10000)^2 >= 1.7051e-12.

By the nonnegative three-defect identity, limsup c_N <= gamma - 8.5255e-13. Subsequence argument covers also c_N<0.94. This is explicit strict nonattainment for the fixed HZ certificate. It does not improve the registered 2sqrt(2)/3 coefficient, which would need a loss exceeding about 2.834e-5. It is an independent variance loss, not a claim about cyclic defect localization or the Umaru renewal profile.

## Reproduction

Save as audit.cjs and run node audit.cjs path/to/pinned/cert_m128_L6_R8.json. Exact BigInt checks of constants, executed on fetched JSON; asymptotic proof written only.

```js
const j=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
const m=BigInt(j.m),ld=BigInt(j.lambda_den),pd=BigInt(j.kernel_den),qd=BigInt(j.weight_den);
let an=0n,bn=0n,A=0n;
function check(x){if(!x)throw Error('failed exact inequality')}
for(let i=0;i<j.R;i++){
  const l=BigInt(j.lambda[i]);
  const p=m*BigInt(j.kernels[i][0]),q=BigInt(j.weights[i][0]);
  check(l>0n && p>0n);
  an+=l*m*j.kernels[i].reduce((s,x)=>s+BigInt(x)**2n,0n);
  bn+=2n*l*j.weights[i].reduce((s,x)=>s+BigInt(x)**2n,0n);
  A+=l*p*p;
  check(250n*q*pd>127n*p*qd);
}
const ad=ld*pd**2n,bd=m*ld*qd**2n;
bn-=BigInt(2*j.L-1)*bd;
check(bn>0n);
check(an*bd*400n**2n>bn*ad*561n**2n);
check(A*1000n>59n*ad);
check(299n*10082n*1000000n>300n*10000n*1002889n);
check((127n*561n-284n*250n)*10000n>17n*250n*561n);
check(2n*71247n**2n>100000n**2n);
console.log({a:Number(an)/Number(ad),b:Number(bn)/Number(bd),
  h0:Math.sqrt(Number(an*bd)/Number(ad*bn)),A0Numerator:String(A),A0Denominator:String(ad),
  firstCellChecks:j.R,lowerLoss:8.5255e-13});
```

Observed h0=1.4027292551219062, A0Numerator=5926267718573141515396539138048, A0Denominator=100000000000000000000000000000000, all eight ratio checks pass. Scalar inequalities are exact.

## Next high-value target

Use the finite-scale budget on the entire cumulative endpoint curve, not just the first cell; add cross-distance costs and simultaneous kernel constraints. The inverse atom overrun can shrink in the continuum limit, so do not extrapolate this fixed-certificate loss into a uniform gap. No Lean build attempted here, PR #38 stays draft.
