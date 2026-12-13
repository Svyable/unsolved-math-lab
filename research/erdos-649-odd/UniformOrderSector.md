# Uniform order sectors: a fixed exponent across all even bases

**WRITTEN unconditional proof; Lean candidate.** This improves the quantifier structure of #190. For each d in {4,6,12}, D=2,3,6 respectively, every even base x=D s² (s≥1), and every prime l>2d, there are two distinct primes r₁,r₂ with ord_{r_i}(x)=d l. The exponent l is fixed independently of x. In particular if p=d l+1 and ord_p(x)=p−1, then p cannot be the largest prime factor of x^m−1 for ANY m>0.

## Exact proof

Put y=x^d and R=y−1. Since x is even, every prime r|R is odd and r∤y. Lifting the exponent gives v_r(y^l−1)=v_r(R)+v_r(l). Therefore any positive f dividing y^l−1 and supported only on primes of R divides R*l. In particular f>R*l forces a fresh prime divisor outside R. This replaces the congruence selection of l in #190 by a uniform valuation budget.

Write z=s*x^((l−1)/2); then Y=D z²=x^l. Use the same Aurifeuilian factors A,B from #190. They satisfy A*B=Phi_d(Y)|Y^d−1, and no common prime >3. Also z≥2 and 2A≥Y, A≤B (expand the polynomial formulas). Let j=l−d−1. Then j≥d≥4, l≤2j+1<2^j≤x^j. Thus x^l=x^d*x^j*x>2l*x^d>2l*R. Consequently A,B>lR, so each contains a fresh prime outside R. The two fresh primes are distinct; the root-order argument from #190 shows each has order d*l (the only possibilities are d or d*l, and d would imply membership in R). Each prime is at least d*l+1 by Fermat. At least one is larger than p=d*l+1. If ord_p(x)=d*l, that larger prime divides every x^m−1 divisible by p. QED.

For example, simultaneously for every even x in the relevant square class:
- p=53, d=4, l=13, X=2s², ord_53(X)=52;
- p=79, d=6, l=13, X=3s², ord_79(X)=78;
- p=373, d=12, l=31, X=6s², ord_373(X)=372.

The exact higher-order hypotheses cannot be removed. 54−1=53 and P(54)=3, a genuine mixed realization in the lower-order sector. We have NOT proved infinitely many primes of form d*l+1, and no such claim is needed for the fixed-sector result. Nor does this prove a full fixed-p exclusion, since smaller orders are possible. Positive mixed bases are even; odd pure-three bases are handled separately in #190.

## Independent checks

Executed exact Python integers for all D=2,3,6, s≤40 with even x, all prime l in (2d,2d+34): 820 splits and 1640 old-support-part tests. Verified identities, divisibility, coprimality, size, nontrivial fresh quotient and old part dividing R*l. All passed. Independently the signed-lattice escape lane #195 passed 19,493 prime-window congruence checks over 505 signed lift cases, and confirmed orders 39,78 and larger axis blockers 8191,157 for p=79. No historical-priority claim.

The proof and regression are not a substitute for the kernel. The new module imports the repaired #190 source and dedicated exact-head CI compiles both and audits 12 new and 9 parent declarations; pending.
