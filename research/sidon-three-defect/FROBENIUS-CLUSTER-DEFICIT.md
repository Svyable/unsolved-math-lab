# Frobenius copies force a strict microscopic Singer deficit

## Exact scope and result

Fix the prime p, let q=p^e tend to infinity, and take the classical trace-zero Singer perfect difference set D modulo v=q²+q+1, or any translate or unit multiple. Let M_q(s) be the largest number of its marks in a cyclic arc of span ≤s (span counts steps). These conclusions are uniform in the arc, the cut, and the translate/unit multiple:

* If s ≤ Cq for fixed C, then M_q(s) = O_{p,C}(√(q log log q / log q)), in particular o(√q).
* For fixed 0≤α<1/2, s≤Cq^{1+α}, and every fixed integer J≥2 with Jα<1/2, one has M_q(s)≤(1/√J+o(1))√q. For example, every α<1/4 admits a factor 1/√2. The same factor holds for s=o(q^{5/4}) at fixed p by choosing the multiplier in the asymptotic interval given below.

This does not cover the whole o(q^{3/2}) range, characteristics p growing arbitrarily with q, non-Singer perfect sets, or Erdős #30 for general Sidon sets.

## 1. Arithmetic: make images without changing the core

The projective trace-zero Singer set consists of the exponents modulo v of nonzero trace-zero elements of F_{q³} modulo F_q^×, using a primitive element. Since Tr(x^p)=Tr(x)^p, multiplication of exponents by p preserves D. For a translate by a of a unit multiple, use the affine symmetry f_t(x)=a+t(x−a) for each t=p^k; the unit multiple commutes with multiplication. The trace construction and its Frobenius symmetry are classical; compare [Ó Catháin's treatment of Singer multipliers](https://doras.dcu.ie/29104/1/OCathainInequivalence.pdf). The estimates here use that symmetry, not just perfect differences.

Let C ⊂ D lie in an arc of span s and have m marks. Its J images C_i=f_t^i(C), 0≤i<J, all have m marks and lie in arcs of spans at most t^i s.

## 2. Geometry: distinct images rarely share marks

For i<j apply f_t^{-i}, reducing the overlap to C∩f_{t^{j−i}}(C). Write u=t^{j−i} and lift the original arc to an ordinary real interval I of length s. The lift of f_u^{-1}(I) is a union of intervals of length s/u, with gaps (v−s)/u between them. If (u+1)s<v, I meets at most one such interval. Injectivity of f_u identifies the overlap with a subset of the original marks in that single inverse strip. Its size z therefore satisfies z(z−1)/2≤s/u, by uniqueness of its positive integer differences. In particular each overlap is at most 1+√(2s/t).

Disjointify the images successively: F_i=C_i minus all preceding images. Then |F_i|≥m−i(1+√(2s/t)). The geometric arcs need not be disjoint. It is their mark sets that are disjoint.

## 3. Budget: disjoint mark sets can share the same geometric window

Let F be the union of the disjointified images, n=|F|. Write R_x(A) for the number of A marks in the window of H consecutive cyclic sites at x, with H>t^{J−1}s. Exact perfect-difference variance is V_D=qH(1−H/v). Nonnegativity of the cross terms in the uncentered square gives

    sum_i |F_i|² (H−t^i s) ≤ sum_x R_x(F)².

Indeed each F_i lies wholly in at least H−t^i s windows. Splitting D into F and D minus F, centered covariance is bounded below by −n(q+1−n)H²/v, because the uncentered covariance product sum is nonnegative. Subtract the square of the mean of F and discard the nonnegative variance of its complement. This yields the useful finite bound

    sum_i |F_i|² (H−t^i s)
      ≤ qH(1−H/v) + [2n(q+1)−n²] H²/v.

For fixed J, the existing single-cluster bound gives n≤Jm=O_J(√q). Choose s/q ≪ t and t^{J−1}s ≪ H ≪ q^{3/2}, with t a power of fixed p. Pairwise intersection is then o(√q), the correction is o(qH), and Jm²≤(1+o(1))q. These conditions can be met if s≤Cq^{1+α} and Jα<1/2: use t of order q^β for any β>α with α+(J−1)β<1/2, rounding down to a power of fixed p. For J=2 the interval exists whenever s=o(q^{5/4}), since then max(1,s/q) ≪ q^{3/2}/s; choose t between the scales, then H between t s and q^{3/2}.

For s≤Cq, choose t a power of p in [(log q)^4,p(log q)^4], J=floor((log q)/(16 log log q)), and H=floor(q^{11/8}). Then t^{J−1}s≤q^{5/4+o(1)}=o(H). Also n=O(J√q) from the existing single-cluster bound and JH=o(q^{3/2}), so the correction is o(qH). The disjointification loss is at most O(J+J√q/(log q)^2)=o(√(q/J)). The budget now gives m≤(1+o(1))√(q/J), as claimed.

## Verification and next gate

`node research/sidon-three-defect/frobenius-cluster-deficit.mjs`. Exact binary-field trace Singer fixtures at q=2,4,8,16; 380,313 inverse-strip overlap checks and 191,817 exact budget checks. Those checks include unit multiples, translations, and varying cyclic origins. The asymptotic result is a written proof, not yet kernel-certified or externally reviewed. The natural next gate is the interval q^{5/4} to o(q^{3/2}), or adapting the symmetry argument to growing characteristic. No #30 constant or priority claim.
