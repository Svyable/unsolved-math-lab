# Erdős 307: joint two-exception localization and factor search

AI-assisted research, December 12, 2026. Stacked on PR #145 at e3be7a1ec3050f67af0ef0086080ff21f5da7d42, whose finite defect-four obstruction is certified. **This is a new attack on the next support size k=1414, not a resolution of that case or the main problem.** Historical novelty not established. The donor technique is classical two-term Egyptian-fraction factorization; Bonfioli's prior work and the reduced-fraction reduction are attributed in parent #145. No external proof code copied.

## Shape before vocabulary

The previous one-largest-prime cutoff fails because S_1413>2. Do not enlarge that same search. Split each candidate into an ordinary prime core and a jointly exceptional tail. A bad denominator is composite OR at least L=50000. A single uniform reciprocal penalty works for either cause.

For 1414 pairwise coprime odd q_i>1, sort their distinct least-prime divisors r_i, so r_i>=p_i (the i-th odd prime) and q_i>=r_i. If q_i is composite then q_i>=r_i^2>=p_i^2. If q_i>=L, its reciprocal is at most 1/L. Write M=10^15 and u(p)=ceil(M/p). For every i:

  u(q_i) <= u(p_i)
  bad_i => u(q_i) <= max(u(p_i^2),u(L)).

The exact prefix has 1414 entries, last 11807. The integer envelope checks give

  U=sum_i u(p_i)=2000190125364102,
  min_i (u(p_i)-max(u(p_i^2),u(50000)))=64695519608.

For D=product q_i, D>=D10=100280245065. Under the normalized slope-two equation T+4=2D, sum_i 1/q_i=2-4/D> (2M-100000)/M. Thus sum_i u(q_i)>=1999999999900000. Three or more bad slots imply

  sum_i u(q_i) <= U - 3*64695519608
                 = 1999996038805278 < 1999999999900000,

contradiction. **At least 1412 of the 1414 denominators are distinct odd primes below 50000. There are at most two exceptional denominators jointly, not two of each kind.** The result assumes the normalized pairwise-coprime odd slope-two setting; the general two-factor transport remains separate.

The preceding two-exception proof is written with independent exact rational and prime checks. Lean certifies the integer penalty gate given the ordered prime list, admissible slots and lower rounded mass (once CI passes). The global ranked least-prime packing, prime enumeration, and real/rational mass transport are not claimed kernel-certified.

## Remove both unbounded variables

Let B=product of the 1412 ordinary primes chosen as core (if fewer than two bad entries, move additional ordinary entries into the tail); let T0=sum B/p on the core and A=2B-T0. Write the remaining denominators x,y>1. Then D=Bxy and T=T0 xy+B(x+y). Therefore

  Axy = B(x+y)+4.

The identity gives A>0; both factors Ax-B and Ay-B are positive. The classical factorization

  (Ax-B)(Ay-B)=B^2+4A

is now the relevant residual equation. Fix a candidate core; order x<=y. Enumerate only positive divisors u of K=B^2+4A with u^2<=K, test v=K/u and the exact residue conditions u+B divisible by A, v+B divisible by A; recover x=(u+B)/A and y=(v+B)/A. Filter x,y>1, odd, distinct, internally pairwise coprime with the core, and the desired defect. This is an exact finite search specification for the normalized k=1414 case. It does not need an a priori cutoff for x,y, and does not assert the enormous core search is practical. Positive factors are proved by (Ax-B)y=Bx+4>0. A=0 is a falsifier for the reverse factorization.

The certified parent character certificate only covers its original literal support window, not these new cores. The correct next flip is a residue sieve on K and on the two factor congruences, coupled to mandatory-prime/reciprocal deficit constraints. Do not reapply the parent's fixed optional-mask contradiction to unknown escape primes. For k beyond 1414 this fixed penalty may allow more exceptions; rederive the bound.

## Gates

The module imports only CharacterCertificate from the pinned parent, not the other expensive row checks. Standalone Lean 4.36.0, fatal warnings, exact-head audit of twelve named declarations, independent normal/optimized Python checks. Source status is a proposed proof until the dedicated CI succeeds. The independent checker reconstructs the prime list via trial division, checks all 1414 penalties and exact rational bounds, and tests the algebra against 86,400 small inputs. The two-escape control deliberately satisfies only the lower mass inequality; it is not an exact solution. No registry or upstream submission.
