# Boundary charging in the actual Erdős 650 neighbor graph

**Scope:** structural progress for the open \(3N\) variant; the full thirteen-point theorem is not asserted. This extension was prepared during a workspace outage. Its dedicated **Erdős 650 boundary defects** workflow must pass at the exact source commit before a kernel claim. Earlier twelve-point CI does not certify the extension.

## Actual-window theorem

Let \(N>0\), \(k\ge0\) be integers and \(A\subseteq\{1,\ldots,N\}\). Define
\[
G=\{b\in\mathbb N:k<b<k+3N,\ \exists a\in A,\ a\mid b\},\qquad T=A\setminus\{N\}.
\]
Let \(L_0=G\cap(k,k+N)\), \(M_0=G\cap[k+N,k+2N)\), \(M=G\cap(k+N,k+2N]\), and \(R=G\cap(k+2N,k+3N)\). The new bounds are
\[
k+N\in G\Longrightarrow |T|+|L_0|\le |L_0||M_0|,\qquad
k+2N\in G\Longrightarrow |T|+|R|\le |M||R|.
\]
They concern the actual multiples at the same endpoint.

If \(N\in A\) and \(N\mid k\), both cuts are present and \(|M_0|=|M|\). With the standard counts \(s=|A|\), \(l=|L_0|+1\), \(m=|M|\), \(r=|R|\), this gives
\[
\boxed{s-1\le(l-1)(m-1),\qquad s-1\le(m-1)r.}
\]
The previous aligned capacities were \((l-1)m\) and \(mr\).

## Proof: inject boundary cells into holes

Consecutive multiples crossing \(k+N-1\) inject \(T\) into \(L_0\times M_0\); the pair's gap recovers its stride. Call the image \(E\), and put \(u_0=\min L_0\) when nonempty.

For each \(u\in L_0\), either \((u,k+N)\notin E\), in which case charge that hole, or its stride is \(a=k+N-u\in T\). In the latter case the next multiple is \(w=k+N+a=2(k+N)-u\in M_0\); charge \((u_0,w)\).

The first multiple after \(k\) for every \(a\in T\) lies in \(L_0\) and is at most \(k+a\), so \(u_0\le k+a\). Therefore \(w-u_0\ge N\), whereas every pair in \(E\) has gap strictly smaller than \(N\). The charged cell is absent. The two kinds of charges use different columns, and reflection is injective, so all \(|L_0|\) charges are distinct. The empty-left case is immediate.

For the right bound, put \(z_0=\max R\). A selected boundary pair \((k+2N,z)\) has stride \(a=z-(k+2N)\) and preceding multiple \(w=k+2N-a\in M\). The last multiple before \(k+3N\) gives \(k+3N\le z_0+a\), hence \(z_0-w\ge N\). Charge the missing cell \((w,z_0)\); nonselected boundary cells charge themselves. Again the charges are distinct.

## Exact thirteen-point wall

The scalar theorem **aligned_thirteen_profile** proves that a deficient aligned profile with \(s\le13\) must have \(s=13\) and
\[
(l,m,r)=(3,7,2)\quad\hbox{or}\quad(4,5,3).
\]
The Lean variable \(l\) counts the strict left interior, so its tuples are \((2,7,2)\) and \((3,5,3)\). These are relaxed cardinality profiles, not arithmetic counterexamples. The actual finite partition and its transport are explicit in **neighbor_partition** and **aligned_deficient_thirteen**: every actual aligned deficiency through thirteen has one of these shapes.

There is also a written elimination of the first branch using the existing half-cut inventories. Let \(i,j\) count lower/upper middle points and \(c\) count single-middle strides. Then \(i+j=7\), \(c\le6\), and \(24\le3i+2j+c\). A single row whose midpoint is in the lower half cannot use the known left boundary: a right coordinate \(>k+2N\) would put its midpoint above \(k+3N/2\). Thus the low-single inventory is at most \((l-1)r\), giving \(12\le jr+(l-1)r=2(j+2)\), a contradiction.

The module separately states **low_midpoint_capacity** and **aligned_three_seven_two_impossible**. Instantiating the former on the actual single-hit set and combining it with all private definitions of HalfCut.lean remains a transport step. **Written aligned wall:** \((4,5,3)\). **Actual Lean result after its gate:** both strengthened capacities, with the scalar/geometric pieces separately certified. No full \(f_3(13)=13\) or nonaligned thirteen-point claim.

## A thirteen-point actual-neighborhood partial

The theorem **neighborhood_card_thirteen_of_two_cuts** proves:
\[
|A|\le13,\quad N\notin A,\quad k+N,k+2N\in G
\quad\Longrightarrow\quad |G|\ge|A|.
\]
Here \(A\subseteq[1,N]\) and \(G\) is the actual neighbor union above. These are explicit geometric hypotheses, not unproved analytic inputs. Since \(T=A\), the two capacity left sides are \(s\), rather than \(s-1\). The exact finite partition gives \(|G|=|L_0|+|M|+|R|+1\), and no deficient profile with \(s\le13\) satisfies both capacities. This is a bound on the whole neighborhood under cut membership; it does not assert that every Hall subset inherits those cut hypotheses or provide a full thirteen-point matching theorem.

## Controls and certification

Cut membership cannot be removed:

- \(N=3,k=2,A=\{2\}\) gives \(G=\{4,6,8,10\}\), \(L_0=\{4\}\), \(M_0=\{6\}\). The missing first cut is 5; the unsupported bound would read \(2\le1\).
- \(N=3,k=1,A=\{2\}\) gives \(G=\{2,4,6,8\}\), \(M=\{6\}\), \(R=\{8\}\). The missing second cut is 7; the unsupported bound again reads \(2\le1\).

The independent checker enumerates all \(A\subseteq[1,N]\), \(1\le N\le10\), \(0\le k\le3N\): 57,348 windows. It checks crossing images, distinct actual missing-cell charges, strict endpoints, empty supports, both falsifiers and the exact relaxed profile list. A genuine thirteen-stride case and the sharp two-stride case are also checked. For \(N=2,k=2,A=\{1,2\}\), both capacities attain equality; replacing \(m-1\) universally by \(m-2\) is false. Explicit exceptions remain active under Python optimization. These checks are diagnostics, not Lean premises.

The dedicated gate compiles twice with warnings as errors, forbids proof placeholders/native decisions, and checks thirteen transitive axiom lists against only propext, Classical.choice and Quot.sound. Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are pinned.

## Attribution and transfer ledger

The original two-length problem is prior work: [van Doorn–Li–Tang](https://arxiv.org/abs/2603.28636). The present geometry builds on [Lab PR 130](https://github.com/Svyable/unsolved-math-lab/pull/130), source 2b6d02a1108ce898a26bfc9c0df38b37adc6b898. The new source is independently written. No historical priority claim is made.

After this module's exact commit passes its gate: finite hole injection; actual left/right charging; aligned capacities; actual two-profile reduction; the thirteen-point neighborhood bound under both cuts and absence of (N); lower-midpoint exclusion. Still open: full thirteen-point Hall closure, elimination of \((4,5,3)\), nonaligned thirteen-point cases, and novelty priority.
