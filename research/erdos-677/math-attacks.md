# Erdős #677 — math attacks (piece C)

Status labels used below: **PROVED HERE** = proved in this note from the
definitions; **EXTERNAL** = standard/published input, not re-proved and not
claimed as original; **OPEN / UNPROVED** = plausible strengthening for which
this note gives no proof. In particular, any published small-$k$ cutoff
(e.g. in the $k\le 6$/$7$ range) is external literature, is not claimed here,
and is not used below. Nothing here proves the full conjecture.

## 0. Setup

For integers $k\ge 1$, $x\ge 0$,
$$
M_k(x)=\operatorname{lcm}(x+1,\dots,x+k),\qquad
P_k(x)=\prod_{i=1}^{k}(x+i),\qquad
D_k(x)=\frac{P_k(x)}{M_k(x)}\in\mathbb Z_{>0}
$$
($D_k$ is the *defect*: the overlap factor of the block).
The target is: $M_k(m)\ne M_k(n)$ whenever $m\ge n+k$.
Assume, for contradiction / necessary conditions, a **collision**
$$
M_k(n)=M_k(m)=:L,\qquad d:=m-n\ge k,\qquad k\ge 2
$$
($k=1$ is trivial: $M_1(x)=x+1$; $k=2$ is killed in §4 below).
Write the blocks as
$$
a_i=n+i,\qquad b_j=m+j=n+d+j\qquad (1\le i,j\le k),
$$
so $b_j-a_i=d+j-i\in[d-k+1,\,d+k-1]$, a positive integer since $d\ge k$.
Call $s=j-i\in[-(k-1),k-1]$ a *displacement* and $d+s$ a *shift*.
Write $\Lambda_T=\operatorname{lcm}(1,\dots,T)$, $\psi(T)=\log\Lambda_T$.

## 1. Prime-power transport; the later block is power-smooth

**Theorem 1 (PROVED HERE).** Let $p$ be prime, $e=v_p(L)$, $q=p^e$.
Then there exist $i,j$ with $q\mid a_i$ and $q\mid b_j$; hence
$$
q\mid d+j-i\quad\text{for some }s=j-i\in[-(k-1),k-1],
\qquad q\le d+k-1.
$$
Consequently
$$
\boxed{\;L\ \Big|\ M_{2k-1}(d-k)=\operatorname{lcm}(d-k+1,\dots,d+k-1)\;}
\qquad\text{and}\qquad L\mid\Lambda_{d+k-1}.
$$
Moreover every block element divides $M_{2k-1}(d-k)$, and for every
$x\in\{a_i\}\cup\{b_j\}$ and every prime $p$,
$$
p^{v_p(x)}\ \text{divides some shift }d+s,\qquad p^{v_p(x)}\le d+k-1.
$$
In particular **the later block has no prime factor $>d+k-1$ and no
prime-power divisor $p^{v_p(b_j)}>d+k-1$** (same for the earlier block).

*Proof.* $e=\max_i v_p(a_i)=\max_j v_p(b_j)$ since both lcms equal $L$;
pick attainers $i,j$. Then $q\mid b_j-a_i=d+j-i>0$. Thus each prime power
$q\Vert L$ divides the shift-lcm; these $q$ are pairwise coprime, so their
product $L$ divides it. Also $q\le d+k-1$, so $q\mid\Lambda_{d+k-1}$, and
again $L\mid\Lambda_{d+k-1}$ (weaker, since the shift-lcm already divides
$\Lambda_{d+k-1}$, but the $\psi$-bound in §5 is useful when $k\asymp d$).
Block elements divide $L$. For $x$ in a block, $v_p(x)\le e$, so
$p^{v_p(x)}\mid p^e=q\mid d+s$ for the attainer displacement $s$. ∎

**Corollary 1.1 (prime-in-block kill, PROVED HERE).** If some $b_j$ has a
prime factor $p>d+k-1$ — in particular if $( \max(m,d+k-1),\,m+k]$
contains a prime — there is no collision. (Feeding prime-gap theorems
into this is EXTERNAL input; e.g. the adjacent case $d=k$ in the
literature uses Sylvester–Schur/Nagura-type inputs. Not re-proved here.)

## 2. Transport matrix, packets, displacement charging

For each prime $p\mid L$ choose attainers $i(p),j(p)$ as in Theorem 1
(choice matters when the maximum valuation is attained more than once;
packets are **not canonical**, see §7). Define packets
$$
L_{i,j}=\prod_{\substack{p:\,i(p)=i,\,j(p)=j}} p^{v_p(L)},\qquad
L_s=\prod_{j-i=s}L_{i,j}\quad (|s|\le k-1).
$$

**Theorem 2 (PROVED HERE).** With any such choice:
1. $L=\prod_{i,j}L_{i,j}=\prod_s L_s$, all factors pairwise coprime.
2. $L_{i,j}\mid\gcd(a_i,b_j)=\gcd(a_i,d+j-i)\mid d+j-i$.
3. Row packet $\prod_j L_{i,j}\mid a_i$; column packet $\prod_i L_{i,j}\mid b_j$.
4. **Displacement packet:** $L_s\mid d+s$ for every $s$.
5. **Charging:** $\displaystyle \log L=\sum_s\log L_s\le\sum_{s=-(k-1)}^{k-1}\log(d+s)$,
   i.e. $L\le\prod_{t=d-k+1}^{d+k-1}t$; Theorem 1 sharpens this to
   $L\mid\operatorname{lcm}(d-k+1,\dots,d+k-1)$.

*Proof.* (1) is the prime-power factorisation of $L$ grouped by chosen
attainers. (2): each prime power in $L_{i,j}$ divides both $a_i$ and $b_j$,
hence their gcd, and the factors are coprime; $\gcd(a_i,b_j)=\gcd(a_i,b_j-a_i)$.
(3): row factors are coprime and each divides $a_i$. (4): each prime power
in $L_s$ divides $d+s$ by Theorem 1, and they are coprime, so their product
divides $d+s$. This is the key gain over (2): grouping by displacement
charges each prime power once against a single shift, not once per pair.
(5) follows from (4). ∎

**Method ceiling (PROVED HERE).** Charging alone cannot beat the exponent
in §5: $\log M_{2k-1}(d-k)=(2k-1)\log d+O_k(1)$ as $d\to\infty$ with $k$
fixed (since $M_{2k-1}(d-k)=P_{2k-1}(d-k)/D_{2k-1}(d-k)$ and $D$ is bounded
in terms of $k$ only, Theorem 4). So the inequality $\log L\le\log
M_{2k-1}(d-k)$ is consistent with $m$ as large as $\asymp_k d^{\,2-1/k}$.
Beating that exponent needs input beyond packet charging (e.g. that the
block elements themselves are shift-smooth, §6, or prime gaps, Cor. 1.1).

## 3. Two-sided divisor constraints via gcds

**Lemma 3.0 (PROVED HERE).** If $x\mid\prod_j y_j$ then
$x\mid\prod_j\gcd(x,y_j)$.
*Proof.* At each prime $p$: if some $v_p(y_j)\ge v_p(x)$ then
$\min(v_p(x),v_p(y_j))=v_p(x)$ for that $j$; else
$\sum_j\min(v_p(x),v_p(y_j))=\sum_j v_p(y_j)\ge v_p(x)$. ∎

**Theorem 3 (PROVED HERE).** In a collision, for every $i$ and $j$,
$$
a_i\ \Big|\ \prod_{j=1}^{k}\gcd(a_i,b_j)
=\prod_{j=1}^{k}\gcd(a_i,\,d+j-i)
\ \Big|\ \prod_{j=1}^{k}(d+j-i),
$$
$$
b_j\ \Big|\ \prod_{i=1}^{k}\gcd(a_i,b_j)
=\prod_{i=1}^{k}\gcd(b_j,\,d+j-i)
\ \Big|\ \prod_{i=1}^{k}(d+j-i).
$$
Also $L\mid\prod_{i,j}\gcd(a_i,b_j)\mid\prod_{s}(d+s)^{k-|s|}$
(weaker than Theorem 1, recorded because it is what the raw gcd matrix gives).

*Proof.* $a_i\mid L\mid\prod_j b_j$ (lcm divides product), so Lemma 3.0
applies with $x=a_i$, $y_j=b_j$; symmetrically for $b_j$. For $L$: each
$q\Vert L$ divides some $\gcd(a_i,b_j)$ (attainers), so $v_p$ of the full
product is $\ge v_p(L)$ for every $p$. ∎

Note the diagonal $\gcd(a_i,b_i)=\gcd(a_i,d)$ captures only prime powers
dividing $d$; off-diagonal transport is essential (§7).

## 4. The defect: prime-power identity, bound, period, cancellations

For a prime $p$ and $e\ge1$ let $c_{p,e}(x)=\#\{1\le i\le k: p^e\mid x+i\}$.

**Theorem 4 (PROVED HERE).**
1. **Identity:** $\displaystyle v_p(D_k(x))=\sum_{e\ge1}\bigl(c_{p,e}(x)-\mathbf 1_{c_{p,e}(x)>0}\bigr)$,
   and only terms with $p^e<k$ can be nonzero.
2. **Bound:** $D_k(x)\mid (k-1)!$ for all $x$. (Sharp: e.g. $D_4$ attains $6$,
   $D_7$ attains $720$; finite check.)
3. **Period:** $D_k$ is periodic with period dividing
   $$
   Q_k=\operatorname{lcm}\{\,p^e : p^e<k,\ p^e\nmid k\,\}\qquad(\text{empty lcm}=1).
   $$
   E.g. $Q_2=1$, $Q_3=2$, $Q_4=3$, $Q_5=12$, $Q_6=20$, $Q_7=60$, $Q_8=105$.
4. **Collision consequences:** $D_k(m)>D_k(n)$ and
   $$
   \frac{P_k(m)}{P_k(n)}=\frac{D_k(m)}{D_k(n)},\qquad
   \Bigl(1+\frac{d}{\,n+k\,}\Bigr)^{k}\le\frac{D_k(m)}{D_k(n)}
   \le\Bigl(1+\frac{d}{\,n+1\,}\Bigr)^{k}.
   $$
5. **Period-aligned kill:** if $Q_k\mid d$ then $D_k(m)=D_k(n)$, contradicting
   (4): **no collision**. In particular $k=2$ never collides ($Q_2=1$),
   and for $k=3$ any collision would need $d$ odd.
6. **Cancellations mod $d$ and mod $k$:**
   $v_p(D_k(m))-v_p(D_k(n))=\sum_e\bigl(c_{p,e}(m)-c_{p,e}(n)\bigr)$
   where the sum may be restricted to $e$ with $p^e<k$, $p^e\nmid k$,
   $e>v_p(d)$ only: every term with $e\le v_p(d)$
   vanishes because $m\equiv n\pmod{p^e}$, and every term with $p^e\mid k$
   is constant in $x$. Hence
   $$
   \bigl|v_p(D_k(m))-v_p(D_k(n))\bigr|
   \le \#\{e: e>v_p(d),\ p^e<k,\ p^e\nmid k\},
   $$
   since $c_{p,e}(x)\in\{\lfloor k/p^e\rfloor,\lceil k/p^e\rceil\}$ differs
   by at most $1$ between any two $x$.

*Proof.* (1) $v_p(P_k(x))=\sum_i v_p(x+i)=\sum_e c_{p,e}(x)$ and
$v_p(M_k(x))=\max_i v_p(x+i)=\sum_e\mathbf 1_{c_{p,e}(x)>0}$; subtract.
If $p^e>k$ then $c_{p,e}\le1$; if $p^e=k$ then $c_{p,e}=1$ exactly; either
way the term is $0$.
(2) If $c_{p,e}\ge1$, the multiples of $p^e$ in the block are spaced $p^e$
apart inside an interval of length $k-1$, so
$c_{p,e}-1\le\lfloor (k-1)/p^e\rfloor$; if $c_{p,e}=0$ the term is $0$.
Summing, $v_p(D_k(x))\le\sum_e\lfloor(k-1)/p^e\rfloor=v_p((k-1)!)$.
(3) By (1) only $p^e<k$ matter. If $p^e\mid k$ then $c_{p,e}(x)=k/p^e$ for
all $x$ (constant). Otherwise $c_{p,e}(x)$ depends only on $x\bmod p^e$,
and $p^e\mid Q_k$.
(4) $P_k(m)/D_k(m)=L=P_k(n)/D_k(n)$; $P_k$ is strictly increasing, so
$D_k(m)>D_k(n)$. The bounds are termwise:
$(n+d+i)/(n+i)$ is decreasing in $i$, between $1+d/(n+k)$ and $1+d/(n+1)$.
(5) Immediate from (3)+(4).
(6) From (1), $v_p(D_k(m))-v_p(D_k(n))=
\sum_e[(c_{p,e}(m)-c_{p,e}(n))-(\mathbf1_{c_{p,e}(m)>0}-\mathbf1_{c_{p,e}(n)>0})]$.
For $p^e<k$ we have $c_{p,e}\ge1$ for all $x$ when $p^e\le k$... precisely:
a block of $k$ consecutive integers always contains a multiple of $p^e$ if
$p^e\le k$, so the indicator terms are both $1$ and cancel; for $p^e>k$
both $c$'s are $\le1$ and each bracket is $0$ by (1); for $p^e=k$,
$c=1$ both sides. So only $p^e<k$ survive, as a plain difference of $c$'s.
If $e\le v_p(d)$ then $m\equiv n\pmod{p^e}$ so $c_{p,e}(m)=c_{p,e}(n)$.
If $p^e\mid k$, $c_{p,e}$ is constant. The bound follows. ∎

*Remark.* (6) is the quantitative form of (5): the more small prime powers
divide $d$, the fewer defect terms can move, so $\log(D_k(m)/D_k(n))$ is
forced small, while (4) forces it $\ge k\log(1+d/(n+k))$. Thus a highly
$d$-aligned collision needs $n$ large compared with $d$ — but §5 caps $m$
polynomially in $d$. The two only meet at exact alignment $Q_k\mid d$,
because the defect ratio is a ratio of divisors of $(k-1)!$, hence either
$1$ (killed) or $\ge 1+1/(k-1)!$; no continuum argument closes the gap.

## 5. Global inequality and the broadest strip proved here

**Theorem 5 (PROVED HERE).** A collision with $d\ge k$ must satisfy **all** of:
$$
\text{(i)}\quad Q_k\nmid d\ \text{ and }\ D_k(n+d)>D_k(n);
$$
$$
\text{(ii)}\quad \frac{(m+1)^k}{(k-1)!}\ \le\ L\ \Big|\ M_{2k-1}(d-k)
\ \le\ (d+k-1)^{2k-1},
\qquad\text{so}\qquad
m+1\le \bigl((k-1)!\bigr)^{1/k}(d+k-1)^{\,2-1/k};
$$
$$
\text{(iii)}\quad \frac{(m+1)^k}{(k-1)!}\le L\le (n+k)^k,
\qquad\text{so}\qquad
m+1\le\bigl((k-1)!\bigr)^{1/k}(n+k);
$$
$$
\text{(iv)}\quad k\log(m+1)-\log((k-1)!)\ \le\ \log L\ \le\
\min\Bigl\{\sum_{t=d-k+1}^{d+k-1}\log t,\ \psi(d+k-1)\Bigr\};
$$
(v) every prime-power divisor $p^{v_p(x)}$ of every block element $x$
divides some shift $d+s$ and is $\le d+k-1$ (Theorem 1).

*Proof.* (i) is Theorem 4(4)(5). (ii): $L=P_k(m)/D_k(m)\ge(m+1)^k/(k-1)!$
by Theorem 4(2); $L\mid M_{2k-1}(d-k)$ by Theorem 1 and
$M_{2k-1}(d-k)\le P_{2k-1}(d-k)\le(d+k-1)^{2k-1}$.
(iii): $L=M_k(n)\le P_k(n)\le(n+k)^k$. (iv) combines (ii) with
$L\mid\Lambda_{d+k-1}$. ∎

**Collision-free strip (contrapositive, PROVED HERE).** No collision if
any of: $Q_k\mid d$; or $D_k(n+d)\le D_k(n)$; or
$m+1>((k-1)!)^{1/k}(d+k-1)^{2-1/k}$; or $m+1>((k-1)!)^{1/k}(n+k)$; or the
later block has a prime factor $>d+k-1$.
For **fixed $k$** this kills all sufficiently large $m$ with
$d\le c_k\, m^{k/(2k-1)}$ (roughly $d\lesssim\sqrt m$), and all $m$ with
$m/n$ large compared with $k$ (since $((k-1)!)^{1/k}<k$).
For **$k$ growing**, (iv) with $\psi(T)=(1+o(1))T$ (EXTERNAL: PNT/Chebyshev)
kills the regime $k\log m\gg d+k+\log((k-1)!)$.

**Distinct from the full target.** The remaining regime after Theorem 5 is
genuinely large: $d\gg_k m^{k/(2k-1)}$ (e.g. $d\asymp m/k$ is allowed by
(ii)–(iii)), $Q_k\nmid d$, $D_k$ increasing along the shift, and both blocks
$(d+k-1)$-power-smooth with all prime powers dividing shifts. Theorem 5 is
a *strip*, not the conjecture; §2's ceiling shows packet charging cannot
widen the $d$-exponent by itself.

**Candidate global inequality (OPEN).** The full conjecture is equivalent to
$M_k(n+d)>M_k(n)$ for all $d\ge k$ — *not* stepwise monotonicity, which is
false (§7). A sufficient inequality of the shape proved here would need
$$
\frac{(m+1)^k}{(k-1)!}\;>\;M_{2k-1}(d-k)\qquad\text{whenever }d\ge k,\ m\ge n+k,
$$
which is **false as stated** (take $n$ small, $d$ large: RHS $\asymp d^{2k-1}$
beats LHS $\asymp d^k$). So any global proof must use more than
"$L$ divides the shift-lcm": it must use that the *same* $L$ is realised by
two blocks at distance $d$, i.e. the smoothness of the blocks themselves
(§6) or prime distribution in the later block (Cor. 1.1), or Diophantine
input (S-unit/Thue–Siegel finiteness for fixed $k$ is EXTERNAL and
non-effective in the form usually quoted; small-$k$ classifications via
elliptic curves are likewise EXTERNAL).

## 6. CRT / finite-modulus wall

**Proposition 6 (PROVED HERE).** Fix $k$ and $d$. Then a collision has
$m+k\le M_{2k-1}(d-k)$; in particular only finitely many $n$ are possible,
and each block element is a divisor of the fixed integer $M_{2k-1}(d-k)$.
More structurally: let $\mathcal S$ be the set of primes $\le 2k-1$ together
with the prime divisors of the shifts $d-k+1,\dots,d+k-1$. Then every
$a_i$ and $b_j$ is $\mathcal S$-smooth (all prime factors in $\mathcal S$):
a prime $p>2k-1$ dividing a block element divides $L$, hence some shift,
hence lies in $\mathcal S$ by definition; and $p^{v_p(x)}$ divides a shift
(Theorem 1), so the exponent is also controlled by the shifts.

*Why this is a wall, not a construction.* A CRT attempt to *build* a
collision must prescribe $n\bmod q$ for each prime power $q\Vert L$
(attainer position), i.e. $n$ modulo $L$ up to $k^{\omega(L)}$ choices,
while Theorem 5(ii) forces $L\ge(m+1)^k/(k-1)!$ with $n<m$: the modulus
dwarfs the residue being constructed. The congruence conditions are
therefore not freely prescribable — they are exactly the statement that
two length-$k$ blocks at distance $d$ are $\mathcal S$-smooth with identical
prime-power maxima. For fixed $\mathcal S$ this is an S-unit-type finiteness
problem ($a_{i+1}-a_i=1$ in $\mathcal S$-units; EXTERNAL theory), but
$\mathcal S$ grows with $d$, so fixed-$\mathcal S$ finiteness does not
uniformise. Likewise $D_k$'s periodicity (Theorem 4(3)) is a finite-modulus
phenomenon that *kills* aligned shifts but cannot *create* collisions:
$P_k$ strictly increases along any period shift, so $M_k$ does too when
$Q_k\mid d$.

## 7. False / plausible statements, with counterexamples or status

Epistemic note: a statement about *disjoint* collisions ($d\ge k$) cannot be
refuted by counterexample without disproving #677 itself. Items below are
therefore labelled by what exactly is false: the general statement, the
overlapping analogue ($d<k$, where collisions do exist), or the proposed
proof step. Finite values below were recomputed directly.

1. **"$M_k$ is nondecreasing in $x$." FALSE.**
   $M_3(4)=\operatorname{lcm}(5,6,7)=210>168=\operatorname{lcm}(6,7,8)=M_3(5)$.
   Also $M_3(2)=M_3(3)=60$ (overlapping collision, $d=1<k$).
2. **"Every prime power $q\Vert L$ divides $d$." FALSE for overlapping
   collisions; UNPROVED (and not implied by §1) for $d\ge k$.**
   $k=3,n=2,m=3$: $L=60=4\cdot3\cdot5$, $d=1$; the prime powers divide
   shifts $d+s\in\{-1,0,1,2,3\}$ via displacements $s=-1,2,-1$
   respectively — off-diagonal transport is real. For $d\ge k$ the proved
   statement is $q\mid d+s$ for some $|s|\le k-1$ (Theorem 1).
3. **"Transport is diagonal / a matching $i=j$." FALSE** (same example:
   displacements $-1,2,-1$; also $k=5,n=4,m=5$, $L=2520$, prime power $5$
   transports $i=1\to j=5$, displacement $4$).
4. **"Packets $L_{i,j}$ / $L_s$ are canonical." FALSE.**
   $k=7,n=27,m=28$ (overlapping,
   $M_7(27)=M_7(28)=564{,}859{,}680$): the prime power $3\Vert L$ is
   attained at $a$-positions $\{3,6\}$ and $b$-positions $\{2,5\}$, so the
   attainer choice — hence the packet matrix — is not unique. All packet
   *inequalities* in Theorem 2 hold for every choice.
5. **"$D_k$ depends only on $x\bmod k$." FALSE.**
   $D_4(0)=2$, $D_4(8)=6$, $0\equiv8\pmod4$. Correct period: $Q_4=3$
   (Theorem 4(3)); $D_4$ pattern is $2,2,6$ repeating.
6. **"$D_k(x)$ is unbounded as $x\to\infty$ (fixed $k$), so defect growth
   can offset product growth." FALSE.** $D_k(x)\mid(k-1)!$ and $D_k$ is
   periodic (Theorem 4(2)(3)).
7. **"If $x\mid\prod_j y_j$ then $x\mid y_j$ for some $j$; hence each $a_i$
   divides a single shift." FALSE as a general lemma**
   ($6\mid4\cdot9$, $6\nmid4$, $6\nmid9$); the proved version is
   Lemma 3.0 / Theorem 3 (product of gcds). Whether the single-shift
   conclusion holds inside a disjoint collision is UNPROVED: for primes
   $p>k$ it does hold (at most one of $k$ consecutive shifts is divisible
   by $p$, so Theorem 3 forces $p^{v_p(a_i)}$ into that shift — consistent
   with Theorem 1), but for $p\le k$ the exponent can a priori split
   across several shifts, and §3 gives no way to rule that out.
8. **"Periodicity of the block pattern yields collisions at period shifts."
   FALSE.** If $Q_k\mid d$ then $D_k(m)=D_k(n)$ and $P_k(m)>P_k(n)$, so
   $M_k(m)>M_k(n)$ strictly (Theorem 4(5)). Periodicity kills, never creates.
9. **"Charging $\log L\le\sum_s\log(d+s)$ plus $L\ge(m+1)^k/(k-1)!$ rules
   out $d\le\sqrt m$ uniformly in $k$ with constant $1$." UNPROVED as
   stated.** Theorem 5(ii) has the constant $((k-1)!)^{1/k}$ and exponent
   $2-1/k$; for fixed $k$ it does rule out $d\le c_k m^{k/(2k-1)}$ for
   large $m$, but no uniform-in-$k$ constant-$1$ statement follows, and
   §2 shows the method's exponent is a ceiling, not an artefact.
10. **"A prime in the later block always kills the collision." FALSE
    without the size condition.** The kill needs $p>d+k-1$ (Cor. 1.1);
    a prime $p\le d+k-1$ in the later block is perfectly compatible with
    Theorem 1 (it must divide a shift, e.g. $p\mid d+s$).
11. **"$L=\prod_{i,j}\gcd(a_i,b_j)$ (gcd matrix is exact)." FALSE in
    general / overlapping case:** $k=3,n=2,m=3$ gives
    $\prod_{i,j}\gcd(a_i,b_j)=120\ne60=L$; the proved relation is divisibility
    $L\mid\prod\gcd$ (Theorem 3), sharpened by displacement grouping to
    $L\mid\operatorname{lcm}(\text{shifts})$ (Theorem 1).

## 8. What remains / flip lemma

Proved here: transport into shifts (Thm 1), packet charging with its
ceiling (Thm 2), two-sided gcd divisibility (Thm 3), defect identity +
$(k-1)!$ bound + essential period $Q_k$ + aligned kill + mod-$d$/mod-$k$
cancellations (Thm 4), the exact strip (Thm 5), and the CRT/S-unit wall
formulation (Prop. 6).

Open core: the regime $d\gg_k m^{k/(2k-1)}$, $Q_k\nmid d$, $D_k$ increasing,
both blocks shift-smooth. A flip lemma must do one of:
(a) show a length-$k$ block at height $m$ with all prime powers dividing
shifts in $[d-k+1,d+k-1]$ forces $d$ comparable to $m$ *and* then derive a
contradiction from the second block (smooth-block / S-unit input,
uniform in $d$); or
(b) produce, via prime distribution, a prime factor $>d+k-1$ in the later
block in the remaining regime (needs $k$ large relative to prime gaps at
$m$ — EXTERNAL analytic input, insufficient when $k\ll\log^2 m$); or
(c) a Diophantine argument on $P_k(n+d)/P_k(n)=D_k(n+d)/D_k(n)$ with the
right-hand side in the finite set of ratios of divisors of $(k-1)!$
(fixed-$k$ finiteness is EXTERNAL; effectivity/uniformity in $k$ is the gap).

No part of this note claims the full conjecture, and no published small-$k$
result is claimed as original.
