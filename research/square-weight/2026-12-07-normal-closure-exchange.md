# Normal-closure exchange: unconditional forced deletion and inflation

Status: elementary complete proof, author-side exact free-word replay; independent review and novelty audit pending. Supersedes the representation-only interpretation of the preceding note. Not a counterexample to Conjecture 11.1.

Source for the open problem: Michał Jabłonowski, [arXiv:2612.06088v1](https://arxiv.org/abs/2612.06088), §11. Boyer's two-factor proper-power obstruction is quoted in [Mannan, Theorem 5.9](https://arxiv.org/abs/1103.1577) and in Jabłonowski §11. The exchange proof below is our own; historical novelty unassessed.

## Exchange lemma

For any group G with involution psi, delta(u)=u^-1 psi(u), and arbitrary u,w, the normal closures of {delta(uw)^2, delta(delta(u)^-1 w)^2} and {delta(uw)^2, delta(w)^2} agree.

Put d=delta(u), e=psi(w)w^-1. Since psi(d)=d^-1, delta(d^-1)=d^2. Conjugating the three squared relators by w gives R=(de)^2, S=(d^2e)^2, E=e^2 respectively. The free-group identities

    e^-2 = R^-1 d^-1 S R^-1 d
    S = d R e^-2 d^-1 R

prove both inclusions in the ordinary normal closure, without any finiteness or representation assumption. They are exact equalities in the free group on d,e. This extends to any ambient presentation and additional relators.

## Exact inflation theorem

Start with a free product of odd cyclic groups P with a set of squared twisted relators, one of which is delta(u)^2. Add a cyclic factor <c | c^q=1> of odd order q>1; extend psi by inversion on c. Replace delta(u)^2 by delta(uc)^2 and delta(delta(u)^-1 c)^2. By the exchange lemma, the new presentation is equivalent to retaining delta(uc)^2 and imposing delta(c)^2=c^-4. Since gcd(q,4)=1, c=1; hence the new quotient is canonically isomorphic to the old quotient. The number of factors and squared relators both increases by one, preserving their deficit. Iterate without limit. Conversely, a candidate with this pattern can be deflated exactly.

More generally, if w is supported on a subset of factors leaving at least two untouched, the two-relator exchange allows us to project away the support of w and retain at most one square in the untouched free product. Project further to two factors; Boyer's theorem ensures nontriviality. The pair cannot be a counterexample regardless of word lengths.

## Exact identification of previous family

With P=C_m*C_p*C_q for odd m,p,q>1, let u=ab, w=c. The second chord is delta(ab)^-1 c=b a^2 b c (for m=3, b a^-1 b c). The quotient is precisely

    <a,b | a^m=b^p=(a^-2 b^-2)^2=1> = Delta(m,p,2)

via conjugation of delta(ab) by b and change of cyclic generators (possible because both orders are odd). The standard triangle group is nontrivial, also by Boyer. The c factor is killed in the abstract quotient, not merely Gram representations. If gcd(m,p)=1, the triangle quotient is perfect, irrespective of q. For (m,p)=(3,5), the spherical triangle group is A5.

## Four-factor exact regression

P=C3*C5*C3*C5, with chords

    abcd
    c b a^2 b c d
    b a^2 b c

has quotient exactly A5: deflate d using the first two chords, then c using the resulting abc and the third chord. Both extra factors must be trivial in every representation, while a,b survive. Repeated inflation gives n factors, n-1 squared relations, exact quotient A5, for arbitrary n>=2 and any odd orders of added factors. No counterexample to square weight; this is a genuine counterexample to universal factor survival in the quotient itself. It also supplies a deterministic regression family for normal-generation searches.

## Arithmetic-progression extension

For a finite set J of integer exponents with >=2 distinct entries, choose m in J and g=gcd{|j-m|: j in J}>0. In any group, the normal closure of {(d^j e)^2: j in J} equals the normal closure of {(d^m e)^2,(d^(m+g)e)^2}. Indeed set r=d^m e, so r^2=1. Each remaining square is equivalent to r d^(j-m) r=d^-(j-m). Conjugation respects products and integer powers; Bezout gives the relation for g, and its multiples give all the original equations. If g divides m, this pair is equivalent to {r^2,e^2, r d^g r d^g}; in fact the latter e^2 is redundant because r inverts d^g and thus d^m. If g=1 this is the adjacent-power exchange. For g not dividing m, e^2 need not follow: in C_g*C_2 let d have exact order g, r the involution, e=d^-m r. All original squares vanish but e has infinite order by the free product normal form. This is a generic group counterexample to the overly broad exchange rule, not a twisted-chord construction.

## Reproduction

Run python3 research/square-weight/verify_exchange.py. Local output: PASS: two exact free-word identities, twisted cocycle, four-factor inflation, triangle relator. Author-side check only. No independent reviewer, no novelty audit, no assertion of resolution of the parent conjecture. The next target is an irreducible presentation not admitting these exchanges or projections.
