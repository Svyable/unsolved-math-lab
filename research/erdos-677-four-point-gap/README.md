# A four-point gap for all 22 length-seven ratios

**Written proof.** This note treats the length-seven case of
[Erdős #677](https://github.com/google-deepmind/formal-conjectures/blob/89c8d112e9548c3509a3397cba0e047832052ebc/FormalConjectures/ErdosProblems/677.lean).
The accompanying exact arithmetic check covers the correction table and
the Taylor coefficients. The analytic proof below has no Lean certification.
No priority claim is made.

Write $M(n)=\mathrm{lcm}(n+1,\ldots,n+7)$, $X=n+4$, and
$$
 F(X)=X(X^2-1)(X^2-4)(X^2-9),\qquad D(n)=F(X)/M(n).
$$
The [period-60 reduction](../erdos-677-units/README.md) is elementary.
For each prime power $p^j$, let $c$ count its multiples in the block.
Its contribution to the exponent of $p$ in $D$ is $\max(0,c-1)$.
Only powers at most six can contribute. Thus the residues modulo 60
suffice. Enumerating them gives
$$
 D(n)\in\{12,24,36,48,60,72,120,144,180,240,360,720\}.
$$
A collision with $m\ge n+7$ and $Y=m+4$ requires $F(Y)=rF(X)$ with
$r=D(m)/D(n)>1$. There are 22 possible ratios and $r\le60$.

## Statement

There are absolute constants $C>0$ and $X_0$ with the following property.
Take any one of the 22 ratios and four integer solutions
$(X_i,Y_i)$ of $F(Y_i)=rF(X_i)$ with $Y_i>X_i$ and
$X_0\le X_1<X_2<X_3<X_4$. Then
$$
 X_4\ge C X_1^2 X_2 \ge C X_1^3.
$$
In particular for any fixed $\epsilon>0$ and all sufficiently large $T$,
the interval $[T,T^{3-\epsilon}]$ contains at most three first centers
for the ratio. This restricts the spacing of possible failures.
It leaves the existence of a single collision open.

## Encoding four solutions

Let $\alpha=r^{1/7}$, $s=Y/X$ and $z=X^{-2}$. Dividing by $X^7$ gives
$$
 G(s,z)=s^7-r-14(s^5-r)z+49(s^3-r)z^2-36(s-r)z^3=0.
$$
As $X\to\infty$, also $Y\to\infty$ and $F(T)/T^7\to1$, so $s\to\alpha$.
Here $1<\alpha<2$ and $G_z(\alpha,0)=14\alpha^5(\alpha^2-1)>0$.
The implicit function theorem gives $z=f(s)$ near $(\alpha,0)$.
Set $A=\alpha^2-1$. Equating the first three powers of $u$ gives
$$
 f(\alpha+u)=
 -\frac{\alpha}{2A}u-\frac{5\alpha^2+1}{8A^2}u^2
 +\frac{\alpha^4-20\alpha^2+1}{112\alpha A^3}u^3+O_r(u^4).
$$
The linear and cubic coefficients are both negative. On a sufficiently
small fixed neighborhood, $f'$ is bounded away from zero and $f'''$
is bounded and strictly negative. Hence $|s_i-\alpha|\ll_r X_i^{-2}$
by the mean value theorem. The $s_i$ are distinct since their images
$X_i^{-2}$ are distinct.

Now form the integer determinant with rows
$(1,X_i^2,X_iY_i,Y_i^2)$. Factor out $X_i^2$ from each row. The
resulting row $(f(s_i),1,s_i,s_i^2)$ gives, in absolute value,
$$
 |\Delta|=\left(\prod_i X_i^2\right)
 \left(\prod_{i<j}|s_j-s_i|\right)\frac{|f'''(\xi)|}{6}
$$
for some $\xi$ between the extreme slopes. Indeed, replace $f$ at the
four points by its cubic interpolant. Only the leading coefficient
survives in the determinant, multiplying a Vandermonde determinant.
Applying Rolle's theorem three times to the interpolation error gives
that coefficient as $f'''(\xi)/6$.

Consequently the determinant is nonzero. Integer entries force
$|\Delta|\ge1$, while each pair with $i<j$ contributes a slope gap at
most $O_r(X_i^{-2})$. Thus
$$
 1\le|\Delta|\ll_r (X_1 X_2 X_3 X_4)^2 X_1^{-6}X_2^{-4}X_3^{-2}
 =\frac{X_4^2}{X_1^4 X_2^2}.
$$
The list of ratios is finite, so the constants can be uniform.

## Exact coefficient check

Run `python3 check_gap.py` in this directory. To check the formal substitution,
replace $\alpha$ by an indeterminate $a$ and set $r=a^7$. All three
coefficients have common denominator $B=112a(a^2-1)^3$. Their numerators
over $B$ have degree at most seven. After multiplying by $B^3$, each of
the first four coefficients of $G(a+u,f(a+u))$ has degree at most
$7+3\cdot7=28$ in $a$. The script checks exact vanishing at 29 distinct
integers where $B\ne0$. This proves the polynomial identities by interpolation.
