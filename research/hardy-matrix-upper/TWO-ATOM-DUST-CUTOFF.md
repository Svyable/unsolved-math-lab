# A global dust cutoff on the two-atom Hardy branch

In the compact Hardy problem, all remaining two-atom maximizers with positive dust have normalized profile \((\sqrt{s},1,\sqrt y)\), \(0<y<1\). Strengthen the domain for the outstanding comparison to
\[
 1<a<2,\qquad a<B<1+a,\qquad 0<s<1/28,\qquad 0<y<a^{-4}.
\]
These are necessary conditions for a maximum, not sufficient conditions or a resolution of the global problem. In particular the dust bound is a global rational exclusion, unlike the local saddle test.

## Endpoint derivative as a moment obstruction

Use [the two-weight crossing theorem](TWO-WEIGHT-THEOREM.md) and [saddle-test notation](TWO-ATOM-SADDLE.md). Write \(m=EU^2\) and use the same \(a=EU\), \(B=E[(1+U)/(1+yU)]\), and \(P\). At a maximum the positive roots \(y,1\) of \(f(x)-C\) are simple, with the smaller crossed upwards, and there are no other positive roots. Since positive dust gives \(f(0)=C=S A(0)\), we have \(f'(0)\le0\). All moments used here exist at \(s>0\). Differentiating at zero, \(A'(0)/A(1)=-(a+m)\) and \(A(0)/A(1)=1+a\). Thus
\[
 P(a+m)\ge 2(1+a)^3.
\]
With \(P=2/a\), this gives \(m+a\ge a(1+a)^3\). The existing integration by parts gives \(s(m+a)=B-a\); in particular \(B>a\) and
\[
 s\le (B-a)/(a(1+a)^3).
\]
Also \(B>1\) and \(B<1+a\) are immediate from the definition and \(0<y<1\). The two stationary identities give \(a<2\), \(y=(1+a-B)/(aB^3)<a^{-4}\), and
\[
 2=a+(1+a-B)/B+s a(1+a)^2
 \le a+(1+a-B)/B+(B-a)/(1+a).
\]
If \(0<a\le1\), the upper bound is strictly below 2 at \(1<B<1+a\): as a function of \(B\) on this interval it is strictly convex, and the two endpoint values are \(2a+(1-a)/(1+a)\le2\) and \(a+1/(1+a)<2\). This proves \(a>1\).

## Exact exclusion at dust weight \(1/28\)

The rational stationary formula for \(s\) and the endpoint derivative bound imply
\[
 L_a(B)=B^2-(3+3a-a^2)B+(1+a)^2\ge0.
\]
If \(s\ge1/28\), the moment bound implies \(B\ge b_0=a+a(1+a)^3/28\). Because \(B<1+a\), this forces \(a(1+a)^3<28\), hence \(a<8/5\) since the function is increasing and at \(8/5\) its value is \(17576/625>28\). For \(1\le a\le8/5\), \(L_a(1+a)=(1+a)(a^2-a-1)<0\). The exact polynomial check below gives \(L_a(b_0)<0\) throughout the same range. Convexity then gives \(L_a(B)<0\) for \(b_0\le B\le1+a\), a contradiction.

The finite replay forms \(-28^2L_a(b_0)\), clears denominators under \(a=(5+8t)/(5(1+t))\), and verifies all nine coefficients are positive, including the leading coefficient needed at \(a=8/5\). Run `node research/hardy-matrix-upper/two-atom-dust-cutoff.mjs`. The analytic bridge is written, not Lean-checked.

## Remaining gap

The surviving rectangle still reaches the singular small-dust edge. The rational sign of the saddle test alone cannot be concluded throughout this domain; the next step needs information from the joint Gaussian moments, or an explicit exclusion of boundary strips using the objective gap at the no-dust edge. The exclusion here does not pin a global optimizer, prove uniqueness of an interior critical point, or establish priority.
