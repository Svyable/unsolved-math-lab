# Kousek Question 1.8 when the doubling sizes are unequal

**Written partial answer to the general question.** Let \(G\) be an infinite countable abelian group, let \(Dg=2g\), and suppose
\[
r=|\ker D|<\infty,\qquad \ell=[G:DG]<\infty,\qquad r\ne\ell .
\]
For every Følner sequence \(\Phi\) in \(G\), there is a subsequence \(\Psi\) and a set \(A\subset G\) such that both densities exist,
\[
d_\Psi(A)+d_{\Psi/2}(A)=1,
\]
and \(A\) contains no \(t+B+B\) with \(B\) infinite. Here \(\Phi/2=D^{-1}\Phi\) termwise. This answers [Kousek's Question 1.8](https://arxiv.org/html/2607.18132v2) in all unequal cases, including arbitrary Følner sequences on \(\mathbb Z^d\) for \(d\ge1\), without requiring intervals or boxes. It does not answer the balanced case \(r=\ell\).

## 1. Construct an almost full two-colouring of the sampling windows

Write \(U_n=\Phi_n\cup D^{-1}\Phi_n\), \(m_n=|\Phi_n|\). Call sequences of finite sets \(E_n\) almost invariant when \(|(E_n+g)\triangle E_n|=o(m_n)\) for every fixed \(g\in G\). This property is preserved by finite Boolean set operations. Each Følner set sequence is equidistributed over any fixed finite-index cosets, by translating one coset into another and applying the Følner condition. It follows that
\[
|D^{-1}\Phi_n|\sim(r/\ell)m_n.
\]
Also \(D^{-1}\) preserves almost invariance: for a fixed translation \(g\), the boundary size is at most \(r|(\Phi_n+Dg)\triangle\Phi_n|\), and the same holds for any other almost invariant sequence. Thus \(U_n\) is almost invariant and \(m_n\le |U_n|=O(m_n)\).

For a fixed depth \(K\), build disjoint almost invariant sets \(C_{0,n},C_{1,n}\subset U_n\) with no doubling edges \(x,Dx\) within either set, and with
\[
|U_n\setminus(C_{0,n}\cup C_{1,n})|\le \rho^K|U_n|+o(m_n),
\qquad \rho=\min(r/\ell,\ell/r)<1.
\]
All small-oh estimates are first for fixed \(K\).

**Forward contraction, \(r<\ell\).** With \(n\) suppressed, set \(V_0=U\) and \(V_{j+1}=U\cap D^{-1}(V_j)\). They are nested and almost invariant. Equidistribution and counting fibers give \(|D^{-1}V_j|=(r/\ell)|V_j|+o(m_n)\), so \(|V_K|\le (r/\ell)^K|U|+o(m_n)\). Assign \(V_j\setminus V_{j+1}\) the parity of \(j\), \(0\le j<K\). If \(x,Dx\) both have assigned levels, the level of \(x\) is exactly one more than the level of \(Dx\), by definition of \(V_{j+1}\). The unassigned set is \(V_K\).

**Reverse contraction, \(r>\ell\).** Choose representatives \(C\) for \(G/DG\) containing \(0\). Define \(T(E)=D(E)+C\). For fixed \(g\), translation permutes these cosets; for each \(c\in C\) write \(g+c=c'+Dh_c\). Thus
\[
|(T(E)+g)\triangle T(E)| \le \sum_{c\in C}|(E+h_c)\triangle E|.
\]
Here taking an image cannot increase a symmetric difference. Also \(D^{-1}(D(E))=E+\ker D\), so almost invariance under the finite kernel gives \(r|D(E)|=|E|+o(m_n)\). The cosets in \(T(E)\) are disjoint, giving \(|T(E)|=(\ell/r)|E|+o(m_n)\).

Now set \(V_0=U\), \(V_{j+1}=U\cap T(V_j)\). These sets are nested and almost invariant; \(|V_K|\le(\ell/r)^K|U|+o(m_n)\). Before assigning parities to the levels \(V_j\setminus V_{j+1}\), remove the set
\[
E=\bigcup_{j=0}^{K-1}\ \bigcup_{h\in\ker D} ((V_j+h)\triangle V_j),
\]
of size \(o(m_n)\). For \(x,Dx\in U\) with \(x\notin E\), and \(0\le j<K\), we have
\[
Dx\in V_{j+1}\quad\Longleftrightarrow\quad x\in V_j.
\]
The reverse image of \(Dx\in DG\) uses the unique digit \(0\), so this is equivalent to some \(x+h\) with \(h\in\ker D\) being in \(V_j\); outside \(E\) all of those memberships agree. Consequently, if both endpoints of the edge are assigned levels, the level of \(Dx\) is one more than the level of \(x\). Use the two parities after removing \(E\) and \(V_K\). The removal of \(E\) preserves almost invariance because it has size \(o(m_n)\). This proves the stated estimate.

## 2. Choose the heavier colour and pass to one set

For \(S\subset U_n\) write \(w_n(S)=|S\cap\Phi_n|/m_n+|S\cap D^{-1}\Phi_n|/|D^{-1}\Phi_n|\). The total weight of \(U_n\) is two, and each point has weight at most \(O(1/m_n)\). One of the two independent colours has weight at least \(1-O(\rho^K)-o(1)\). Choose it. A standard slow diagonal choice \(K=K(n)\to\infty\) makes this weight \(1-o(1)\) or larger while retaining almost invariance for every translation: enumerate \(G\), and at depth \(K\) wait until the boundary errors are small for the first \(K\) translations and the fixed-depth volume estimate is accurate. Denote the chosen sequence by \(F_n\). Its weights give \(|F_n|\gg m_n\), hence it is Følner, and \(F_n\cap D^{-1}F_n=\varnothing\) at every chosen stage.

By [Charamaras–Kousek–Mountakis–Radić, Proposition 5.4](https://arxiv.org/html/2504.08649v2), a Følner sequence with doubling overlap zero has a set \(A\) of upper density one along that sequence containing no translated infinite \(B+B\). The proposition applies because \(DG\) is infinite, by finite kernel and infinite \(G\). Along the subsequence where \(|F_n\setminus A|=o(|F_n|)\), one has \(w_n(A)\ge w_n(F_n)-O(|F_n\setminus A|/m_n)\ge1-o(1)\). Pass to a further common subsequence where the two component densities exist. If their sum exceeded one, [Kousek, Theorem 1.1(1)](https://arxiv.org/html/2607.18132v2) would give the prohibited sumset. Hence their sum is exactly one.

## Scope and replay

The contraction loses its force at \(r=\ell\). For example, when doubling has finite order on the group, a forward orbit of bounded length can keep returning to the window; in odd-length cycles there is no exact two-colouring of all vertices. No conclusion is drawn in that case.

The finite script checks the parity mechanism in a nonconvex \(\mathbb Z^2\) window and a finite model of the reverse construction with nontrivial fibers. It does not check Følner limits or replace the cited theorems. Targeted searches for the exact paper, question, Lean and PR turned up no matching formalization or proof of this unequal-case statement; the GitHub search rate limit prevents a definitive absence claim. No Lean or independent referee verification, no priority claim.
