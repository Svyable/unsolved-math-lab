# A reflection obstruction for saturated half cuts

## Exact statement

Let \(L,R\) be nonempty finite subsets of \(\mathbb R\). Write
\(\ell_-=\min L,\ \ell_+=\max L,\ r_-=\min R,\ r_+=\max R\).
Let \(a<b<c<d\), and assume \(\ell_+<a\) and \(d<r_-\).
For \(\rho_z(x)=2z-x\), assume

1. \(\rho_a(L)\subseteq R\cup\{b,c,d\}\);
2. \(\rho_b(L)\subseteq R\cup\{c,d\}\);
3. \(\rho_d(R)\subseteq L\cup\{a,b,c\}\);
4. \(\ell_+-\ell_-<r_- - b\);
5. \(r_+-r_-<c-\ell_+\);
6. \(|L|\ge |R|\ge4\).

**These assumptions are inconsistent.**

In particular, the assertion holds for \(|L|=|R|=n\ge4\). It is an unconditional finite geometric statement. No congruence, Hall hypothesis, solver result, or analytic assumption is a premise.

Status: **WRITTEN proof**. The compact twelve-natural-mark specialization is being formalized separately. Do not transfer certification from another module or from the earlier computational classification.

## Proof

Put \(A=\rho_a(L), B=\rho_b(L), D=\rho_d(R)\).

### 1. Remove the two exceptional middle marks

If \(b\in A\), it is the smallest available target. Since reflection reverses order, \(b=2a-\ell_+\). The largest element of \(A\) is then

\[
2a-\ell_-=\ell_+ + b-\ell_-<r_-.
\]

Consequently every element of \(A\) lies in the three-point set \(\{b,c,d\}\). Reflection is injective, so \(|A|=|L|\ge4\), a contradiction. Thus

\[
A,B\subseteq R\cup\{c,d\}.
\]

Similarly, if \(c\in D\), then \(c=2d-r_-\), and

\[
\min D=2d-r_+=r_-+c-r_+>\ell_+.
\]

All of \(D\) would lie in \(\{a,b,c\}\), contradicting \(|D|=|R|\ge4\). Therefore

\[
D\subseteq L\cup\{a,b\}.
\]

### 2. Two translated copies share a four-point tail

Set

\[
t=2(d-b),\qquad s=2(d-a).
\]

Then \(0<t<s\). Composing reflections gives

\[
L+t=\rho_d(B),\qquad L+s=\rho_d(A).
\]

The containments from Step 1 imply that both translated copies lie in

\[
L\cup F,\qquad F=\{a,b,d,2d-c\}.
\]

The four members of \(F\) are distinct and greater than \(\ell_+\).

Suppose \(t>\ell_+-\ell_-\). Both \(L+t\) and \(L+s\) then lie strictly above \(\ell_+\), so both are subsets of \(F\). Each has \(|L|\ge4\) elements. Since \(|F|=4\), both equal \(F\). Their least elements are \(\ell_-+t\) and \(\ell_-+s\), forcing \(t=s\), a contradiction. Hence

\[
t\le\ell_+-\ell_-<r_- - b.
\]

It follows that

\[
\max D=2d-r_-<b.
\]

Thus the remaining exceptional mark \(b\) is also absent:

\[
D\subseteq L\cup\{a\}.
\]

### 3. A four-point set cannot fit in a three-point tail

Compose with \(\rho_a\):

\[
R-s=\rho_a(D)\subseteq A\cup\{a\}\subseteq R\cup\{a,c,d\}.
\]

If \(s>r_+-r_-\), all of \(R-s\) lies strictly below \(r_-\). It would therefore be contained in the three-point set \(\{a,c,d\}\). But \(|R-s|=|R|\ge4\). Thus

\[
s\le r_+-r_-<c-\ell_+.
\]

Consequently

\[
\min A=2a-\ell_+
       =2d-s-\ell_+
       >2d-c>d.
\]

The containment \(A\subseteq R\cup\{c,d\}\) now gives \(A\subseteq R\).

### 4. A positive translate cannot preserve a finite set

Reflection is injective, so \(|A|=|L|\ge|R|\). Together with \(A\subseteq R\), this forces \(A=R\).

But

\[
B=A+2(b-a)=R+2(b-a).
\]

Every member of \(B\) is greater than \(d\), so \(B\subseteq R\cup\{c,d\}\) reduces to \(B\subseteq R\). This is impossible: the greatest element of the positive translate is \(r_++2(b-a)>r_+\). This completes the proof.

## Application to the balanced thirteen-stride profile

The existing half-cut argument leaves a relaxed profile
\((s,t,\ell,m,r,i,j,c_0,b_0)=(13,13,4,4,4,2,2,10,4)\).
Here \(c_0\) counts single middle hits; it is unrelated to the coordinate named \(c\) above.

The pair-inventory estimate becomes equality:

\[
2t=26=4\cdot2+2\cdot4+10.
\]

Thus both crossing-pair injections must fill their complete rectangles:
\(L\times\{a,b\}\) and \(\{c,d\}\times R\).

Actual divisibility then supplies the three reflection containments:

- a first crossing \((u,v)\) has its next multiple \(2v-u\);
- for \(v=a,b\) in the lower middle half, that next multiple stays inside the strict right endpoint;
- a last crossing \((w,z)\), with \(w=d\) in the upper middle half, has its preceding multiple \(2d-z\), which stays inside the strict left endpoint.

The common stride bound and the same outside gap give the strict spans. If the window is \((k,k+3N)\), then

\[
b-\ell_-\le N,\qquad r_+-c\le N,\qquad r_- -\ell_+>N,
\]

and hence the two required span inequalities.

**Exact formal wall:** construct the sorted finite carriers, derive both surjections from equality in the pair counts, and transport actual next/previous multiples to the three containments. This written argument excludes the balanced profile; it does not exclude all other surviving thirteen-stride profiles and does not establish \(f_3(13)=13\).

## Falsifiers and controls

The cardinality threshold is also sharp for this geometric statement.
Take \(L=\{0,1,2\},(a,b,c,d)=(3,4,5,6),R=\{7,8,9\}\).
Both spans equal \(2\), while both strict comparison gaps equal \(3\).
The reflections are \(\rho_a(L)=\{6,5,4\}\),
\(\rho_b(L)=\{8,7,6\}\), and \(\rho_d(R)=\{5,4,3\}\).
All three containments hold. Thus replacing the lower cardinality bound \(4\)
by \(3\) is false. This is a geometric counterexample, not a divisor or Hall counterexample.

A separate full-theorem boundary counterexample shows that replacing **both** strict spans by non-strict inequalities is false. Take \(L=\{0,1,2,3\}\), \((a,b,c,d)=(4,5,6,7)\), and \(R=\{8,9,10,11\}\). Both spans and both comparison gaps equal \(3\). The three reflected sets are \(\{8,7,6,5\}\), \(\{10,9,8,7\}\), and \(\{6,5,4,3\}\), and all three required containments hold. This establishes joint strictness sensitivity; it does not separately settle weakening only one span condition.

The following equality examples establish sharpness of the endpoint-exclusion lemmas only. They do not satisfy all three simultaneous reflection containments of the full saturation obstruction. They therefore do not establish whether either individual span condition of the full theorem can be weakened.

For the lower endpoint-exclusion lemma, strictness of the span is essential. Take

- \(L=\{1,2,3,4\}\);
- \(a=6,b=8,c=9,d=10\);
- \(R=\{11,12,13,14\}\).

Then \(\rho_a(L)=\{11,10,9,8\}\) contains \(b\), and
\(\ell_++b=\ell_-+r_-=12\).

For the upper endpoint-exclusion lemma, strictness of the span is essential. Take

- \(L=\{1,2,3,4\}\);
- \(a=5,b=6,c=7,d=9\);
- \(R=\{11,12,13,14\}\).

Then \(\rho_d(R)=\{7,6,5,4\}\) contains \(c\), and
\(\ell_++r_+=c+r_-=18\).

Positive lower-cut control:
\(L=\{1,2,3,4\},(a,b,c,d)=(10,12,14,15),R=\{16,17,18,19\}\).
All four lower reflections lie in \(R\), and the lower span is strict.

Positive upper-cut control:
\(L=\{1,2,3,4\},(a,b,c,d)=(5,6,8,10),R=\{16,17,18,19\}\).
All four upper reflections lie in \(L\), and the upper span is strict.

A geometric null showing why actual progression closure is needed:
\(N=24,k=0,L=\{14,16,20,22\},M=\{33,36,37,40\},R=\{50,52,58,60\}\).
Ten outer pairs have distinct half-gaps at most \(N\), with five midpoint pairs in each half. Both adjacent half-grid slope sets are individually distinct and bounded by \(N\). Nevertheless, \(2\cdot33-20=46\notin L\cup M\cup R\), and \(2\cdot40-50=30\notin L\cup M\cup R\). Cardinality and projection evidence alone do not imply the reflection containments.

## Provenance and certification scope

The reflection argument above was derived in this session, after auditing the existing half-cut work and rejecting a false unrestricted projection improvement. No external proof code is used. This is not a historical-priority claim.

An exploratory real-linear solver and finite affine-shape enumeration helped locate the obstruction. Neither is used as a premise of the written proof or of the intended Lean certificate. The large enumeration candidate is separate from the compact proof.

