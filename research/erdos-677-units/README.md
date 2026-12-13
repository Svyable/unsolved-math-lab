# Prescribing the units of both length-seven LCMs

[FC 677 at 89c8d112](https://github.com/google-deepmind/formal-conjectures/blob/89c8d112e9548c3509a3397cba0e047832052ebc/FormalConjectures/ErdosProblems/677.lean) asks about disjoint intervals of **equal** length. Here \(M(n)=\operatorname{lcm}(n+1,\ldots,n+7)\), \(P(n)=\prod_{i=1}^7(n+i)\) and \(D=P/M\). The interval starts at \(n+1\), with \(n=0\) allowed.

## Written theorem

Fix any residues \(r,s\bmod 60\) and any finite list of distinct primes \(p\). For each such prime, choose \(t_p\) with \(p^{t_p}>6\), a precision \(e_p\ge 1\), and **any** unit \(w_p\bmod p^{e_p}\). There exist arbitrarily large integers \(n,m\) with
\[
 n\equiv r,\quad m\equiv s\pmod{60},\qquad m\ge n+7,
\]
such that for every listed prime
\[
 M(n)\equiv M(m)\equiv p^{t_p}w_p\pmod {p^{t_p+e_p}} .
\]
In particular both valuations equal the prescribed finite value \(t_p\). Precision can grow while the valuation stays fixed. The starts can even be chosen with \(m/n\) tending to any prescribed real \(\lambda>1\) for fixed local data.

This strengthens the [common zero test](https://github.com/Svyable/unsolved-math-lab/commit/e00ec8eda3382eb34e043e61564faa4c10d4c0f0). It rules out pruning a residue pair by finitely many comparisons of the two LCM values alone, even after stripping these exact powers. It leaves room for a global restriction forcing smaller valuations, coupling the sites, or bounding the heights.

### Proof

A prime power \(d=p^a\) occurs \(c_d\) times in the seven-term block. Its layer contributes \(\max(c_d-1,0)\) to \(v_p(D)\). Only \(2,4,3,5\) can contribute, so \(D\) is fixed once the starting residue is fixed.

Work with one residue \(r\) and one prime. Write \(t=t_p\). Choose \(j\in[1,7]\) with \(r+j\equiv0\bmod \gcd(60,p^t)\). The gcd is at most five. For a unit \(u\), impose \(n=-j+p^t u\) locally. Every other factor has valuation \(v_p(i-j)<t\). Put \(C=\prod_{i\ne j}(i-j)\). Then \(v_p(D(r))=v_p(C)\). Indeed one can first choose a positive integer \(n\equiv r\bmod 60\) with \(n+j\equiv p^t\bmod p^{t+1}\) by CRT. Its LCM has valuation \(t\) and the other factors account for precisely \(v_p(C)\).

The local polynomial
\[
 G(u)=\frac{C}{D(r)}u\prod_{i\ne j}\left(1+\frac{p^t}{i-j}u\right)
\]
has coefficients with denominators prime to \(p\) after cancellation. Its linear coefficient is a unit \(\alpha=C/D(r)\) and all higher coefficients vanish modulo \(p\). When \(n=-j+p^t u\) lies in the chosen residue, \(M(n)/p^t=G(u)\).

Solve \(G(u)\equiv w_p\bmod p\) uniquely. If a solution is known to precision \(h\ge1\), then
\[
 G(u+p^h d)\equiv G(u)+p^h d\alpha\pmod{p^{h+1}} .
\]
Exactly one next digit works, and the first digit remains nonzero. The resulting condition on \(n\bmod p^{t+e_p}\) agrees with \(r\bmod 60\) on the gcd. Combine over all primes by CRT. Repeat for \(s\). Both starts can now be increased independently by multiples of the common modulus \(B\). Choosing the least allowed \(m\ge\lambda n\) gives \(0\le m-\lambda n<B\) and eventual disjointness. This proves the claim.

The strict threshold matters. In residue \(0\bmod 60\), writing \(n=60h\), exactly one of the seven factors is divisible by four. At \(h\) even its valuation equals two, at \(h\) odd it is at least three. In residue \(1\bmod 60\) the block contains **two** multiples of four, so one is divisible by eight. Here \(t_2=2\) is impossible.

## Lean scope and remaining equation

Seven.lean imports only Init. It proves the interval divisibility characterization and the product correction by reflecting gcds about the new endpoint. It proves that 60 is the least positive period, that a collision requires increasing correction, and that the exact product equation is equivalent to LCM equality. The universal unit theorem above is written. The Lean checks do not certify that argument.

For residues \(n\equiv0,m\equiv4\bmod60\), the corrections are 12 and 60. The declaration Seven.five leaves exactly \(P(m)=5P(n)\), \(m\ge n+7\), in these classes. No integral point is proved or excluded. The 22 ratios agree with [Julsgård's handoff](https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/research/handoffs/HANDOFF-LENGTH-SEVEN.txt). No priority claim for the reduction. The next step is a height-sensitive bound on \((m+4)/(n+4)\) near \(5^{1/7}\) retaining the required signed second-order term.

## Replay

Run `bash research/erdos-677-units/replay.sh` with Lean 4.33.1, Python 3.10+ and Bash. The script audits eleven declarations twice. Independent integer checks recompute prime-power occupations, 1,605 rising residue pairs and the 22 ratios. Both valuation tests prescribe six units at once in all 3,600 pairs, including the starting residues of the ratio-five equation. Mixed lengths 210 and 420, a same-length overlap, and disjoint starts separated by exactly seven serve as controls.
