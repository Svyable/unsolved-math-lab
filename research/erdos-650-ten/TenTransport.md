# Open 3N windows: exact ten-stride transport

## Exact target

For every natural N, every ten-element finite subset A of {1,...,N}, and
every real x >= 1, there are ten distinct natural numbers strictly inside
(x, x+3N), each assigned to a different member of A and divisible by that
member. Equivalently for the definition in TenTransport.lean, fScale 3 10 = 10.

The statement is universal in N and x. The endpoints are both open. The upper
bound 10 follows from injectivity into A, not from an asymptotic estimate.

## Mechanism

The integer-start lemma is public as Erdos650TenTransport.integer_matching.
It actually permits any A with A.card <= 10.

For a deficient Hall subset, split its neighborhood into the left, middle and
right blocks at k+N and k+2N. Consecutive multiples crossing the first cut give
an injection into L x M. At the second cut the stride N may be lost, giving
s <= |M||R|+1. With a deficient neighborhood and s <= 10, the only cardinality
profile is (s, |L|, |M|, |R|) = (10, 2, 5, 2).

The first injection is then onto L x M. Write u<v for the left marks, t for
the least middle mark and T for the largest. Every pair (w,z) in L x M has
an actual stride z-w dividing w. Hence its next multiple 2z-w is forced.
Both left marks are used to handle the strict right endpoint.

The five marks B={2z-v : z in M}, together with u,v,t and e=2T-u,
are nine distinct neighborhood marks. They exhaust the neighborhood.
Every middle mark above t must therefore lie in B, and is at least 2t-v.
But the actual stride t-v also forces 3t-2v. This lies strictly before e
and cannot equal u,v,t,e or any member of B. This contradicts exhaustion.

Taking k=floor(x) transports the integer result to arbitrary real starts
without closing either endpoint.

## Evidence and limits

The dedicated workflow checks the exact branch head, Lean 4.33.1, and
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. It treats Lean warnings as errors
and checks the transitive axiom lists of integer_matching and fScale_three_ten
against propext, Classical.choice and Quot.sound.

check_ten_transport.py independently constructs the divisibility graph and
finds augmenting-path matchings. It checks all ten-subsets of {1,...,N},
10<=N<=14, for four exact rational starts per integer k, 1<=k<=3N:
223,860 positive cases. It includes 40 paired open/closed negative controls
and 100 starts beyond floating-point exactness. The finite replay does not
prove the universal theorem. It remains effective under Python -O.

Proof status must be taken from the dedicated workflow at the exact commit.
A success of a different workflow is not evidence for this declaration.
No historical novelty or full resolution of the original 2N problem is claimed.
