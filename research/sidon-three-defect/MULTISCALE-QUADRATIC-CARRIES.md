# Carry collisions recur at every fixed pair of adjacent scales

Use the [quadratic one-mark-per-cell model](QUADRATIC-JITTER-CARRIES.md): \(a_i=pi+f(i)\), \(0\le i<p\), with \(p\) prime and \(f(i)\) the least residue of \(A i^2+B i+C\) modulo \(p\), \(A\ne0\bmod p\). The marks still have the mean-spacing pair law of a jittered lattice. The stronger negative result is:

1. For **every fixed** \(k\ge1\), the columns of index gaps \(k,k+1\) share \((1/6+o(1))p\) actual positive distances.
2. Any Sidon subset of the marks must delete at least \((1/12-o(1))p\), improving the two-column \((1/24-o(1))p\) floor.

Both limits are uniform in the polynomial coefficients. The second statement follows by taking first \(p\to\infty\) for a fixed block of columns and only then taking the block length to infinity. No simultaneous scaling estimate in \(k,p\) is used.

## Modular owner geometry for neighboring columns

Write \(\ell=k+1\) and \(\Delta=\ell^2-k^2\). Complete the square in the field as \(f(i)=A(i+s_0)^2+\beta\bmod p\). For a residue \(d\), cyclic ownership in each column is unique, since \(f(i+j)-f(i)=2Aj(i+s_0)+Aj^2\bmod p\). Thus, for \(j=k,\ell\), the initial offset of its owner has field value
\[
 U_j(d)=\frac{d^2}{4Aj^2}-\frac d2+\frac{Aj^2}4+\beta .
\]
Let \((a,u,v)\) be the three normalized least residues of \(d,U_k(d),U_\ell(d)\). The shared distance condition, ignoring at most \(k+\ell\) cyclic boundary cases and null boundaries, is the region \(0\le a\le1,\ 0\le u<1-a,\ 1-a\le v<1\). The left owner chooses \(d\) and the right owner chooses \(d-p\).

For a fixed integer frequency \((m,b,c)\), if \(b\ell^2+ck^2\ne0\), the Fourier average is a nonconstant quadratic Gauss sum divided by \(p\), hence goes to zero uniformly in the coefficients. If it vanishes, write \(b=h k^2,c=-h\ell^2\). The remaining linear coefficient is \(m+h\Delta/2\), and the sum is zero unless this coefficient vanishes. Since \(\Delta\) is odd, the only resonant frequencies are integer multiples of \((-\Delta,2k^2,-2\ell^2)\). This vector is primitive; the exact field identity fixes the phase corresponding to the constant terms of \(U_k,U_\ell\). Along any subsequence where that phase converges, the empirical measures therefore tend to Haar measure on the corresponding translated two-torus. The boundary planes of the carry region have zero mass on every such torus (their normals are not parallel to the normal of the torus).

## Why the answer remains one sixth

The carry region has ambient volume \(\int_0^1a(1-a)\,da=1/6\). Its Fourier integral at any nonzero multiple \(h(-\Delta,2k^2,-2\ell^2)\) vanishes: integrate first in \(u,v\). Up to nonzero constants the remaining integral is
\[
 \int_0^1 e^{-2\pi ih\Delta a}(1-e^{-2\pi ih\,2k^2a})
                 (1-e^{2\pi ih\,2\ell^2a})\,da .
\]
The four frequencies are \(h\) times \(-\Delta,-(k^2+\ell^2),k^2+\ell^2,\Delta\), all nonzero integers. Consequently each translated torus assigns mass \(1/6\) to the region, independent of phase. For a precise indicator justification, let \(g\) be the mass of the region on each torus phase. The zero boundary mass makes \(g\) continuous by translation and dominated convergence. The displayed computation gives all its nonconstant Fourier coefficients zero (disintegrate Haar measure along the phase map); hence \(g\) is identically \(1/6\). Compactness now gives the count uniformly for arbitrary coefficient sequences.

## Sum first, delete second

Take adjacent pairs \(k,k+1\) for \(1\le k\le K\). A pair at gap \(j\) has signed in-cell offset in \((-p,p)\); to collide with column \(j+1\) it must have positive offset and to collide with column \(j-1\) it must have negative offset. Thus a given pair participates in at most one counted collision, since each column has unique modular owners. Each deleted mark removes at most two pairs per column, so it addresses at most \(2(K+1)\) counted collisions. If \(d_p\) marks are removed to make a Sidon set, then
\[
 \liminf_{p\to\infty} d_p/p\ \ge\ \frac{K}{12(K+1)}.
\]
Taking all fixed \(K\) proves \(1/12\).

## Verification and next task

Core Lean checks the one-side property and the integer count-to-deletion inequality; the Fourier argument and incidence counting are written proofs. The exact replay checks 27,097 owner collisions, uniqueness of the paid pair, and the degree cap. At \(p=100003\) all eight tested adjacent-column counts lie in \([16621,16797]\), near \(p/6\). Run `python3 multiscale-carry-replay.py` and `lean -DwarningAsError=true MultiscaleCarry.lean`. Historical priority is not claimed.

**Next task for Muse:** determine whether the incident collision degrees actually concentrate across a growing but sublinear band of columns. That, or a sharp high-degree tail, could improve the worst-case deletion factor. General near-extremal Sidon sets need not be grids; no Erdős #30 upper-bound improvement is asserted.
