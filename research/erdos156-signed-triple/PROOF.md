# Erdős 156: signed-triple fourth-moment coverage deficit
Date: 2026-12-12. Status: unconditional written proof candidate; novelty pending external review; not Lean certified. AI-assisted derivation. No claim on the parent problem, no Palomar submission.

## Statement
A is a nonempty inclusion-maximal strong Sidon subset of [1,N], including diagonal sums; m=|A|, N>=100. Then
    4000*(N-2*m^2) < 1999*max(2*N,m^3).
All arithmetic on the left is integer/real, not truncated Nat subtraction.
Consequently, if M(N) is the minimum such m,
    liminf M(N)^3/N >= 4000/1999 > 2.
The ordinary ordered-triple counting coefficient is 2+o(1); this strengthens it by a strict absolute gap.

## Proof
If x outside A cannot be added, a nontrivial collision involving x has form x+a=b+c or 2*x=b+c (a,b,c in A). Outside E=A union (2A-A, diagonal b=c only) union integral midpoints of distinct pairs, it must have two ordered triples with b!=c. Intersect E with [1,N]. Its size is at most m+m^2+m(m-1)/2 <= 2m^2.

Let X1,X2,X3 be iid uniform on A/N, Y=X1+X2-X3 with law nu, U_N uniform on {1/N,...,1}. Let mu=E Y, v=Var X1, k=E (X1-E X1)^4. Independence gives Var Y=3v and E(Y-mu)^4=3k+18v^2>=21v^2=(7/3)(Var Y)^2 by Cauchy-Schwarz.

Suppose dTV(nu,U_N)<=delta=1/2000. Both laws are supported on [-1,2], hence |mu-E U_N|<=3delta. E U_N=(N+1)/(2N), so for N>=100 the distance from any point in [-1,2] to mu is <1.507. Thus centered second and fourth power tests take values in [0,3] and [0,6]. By TV comparison, using Var U_N=(N^2-1)/(12N^2) and fourth central moment (N^2-1)(3N^2-7)/(240N^4)<=1/80, with its third central moment zero:
    Var Y >= L=1/12-1/120000-3/2000
    E(Y-mu)^4 <= H=1/80+(3/2000)^2/2+(3/2000)^4+6/2000.
Exact rational calculation: (7/3)L^2-H=1941009919/16000000000000>0, contradiction. So dTV>1/2000.

Mass of each x/N outside E is at least 2/m^3. Hence
    1-dTV >= max(0,N-|E|)*min(1/N,2/m^3)
             >= max(0,N-2m^2)*2/max(2N,m^3).
The result follows. On any subsequence with m^3/N bounded, m^2/N tends to zero, so dividing by N gives liminf >=4000/1999. Unbounded subsequences do not lower the liminf.

## Novelty and provenance
- Parent upper bound resolved: Howe, Huffman, Kohlmeyer and Kruer, hexagon:2611.00767v1, CC BY 4.0, https://hexagonmath.org/2611.00767v1 . Proposition 1.2 has coarser counting bound. We do not copy their proof.
- https://github.com/google-deepmind/formal-conjectures/pull/9341 links upper-bound proof, Palomar PALOMAR-2026-12-09-000019.
- Related finite group constructions and counting research: https://erdosproblems.ai/wiki/research/small_maximal_sidon_attack . Integer fourth-moment deficit is distinct from cyclic group coverage; no exhaustive duplicate search or best-known-bound certification.
- Exact novelty of the lower bound and mechanism not established. Repository has no LICENSE at root as checked; do not assume reuse license for code, obtain owner's license selection.

## Lean target plan (not checked)
First rational finite theorem: for v,k : Q, 0<=v, L<=v, k<=H, 7*v^2<=3*k implies False. Then prove iid signed triple fourth identity as finite sums, TV comparison, coverage from exact Sidon predicate, and asymptotic corollary last. Use separate project pinned Mathlib and Lean v4.36.0 (proposed); verify actual upstream definitions/version before any bridge. lake build exit 0; reject sorry/admit/custom axioms; #print axioms every exported theorem; exact-head CI and statement identity. No Lean executable available for this run. No certification by paper or Python.

## Falsifier and tests
Correlated copies X3=X2 make Y=X1 uniform, violating the independent fourth-moment barrier. Check positive, boundary, diagonal pair and coverage tests; exact Fraction checker in check156.py. Finite tests do not establish universal claims.
