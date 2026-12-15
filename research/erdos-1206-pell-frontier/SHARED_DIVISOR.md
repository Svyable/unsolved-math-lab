# Primitive shared-divisor sector

Certified parent #187 at e0ccef6c8fa8651b3894cd4445cab67e94360246, job 151272163642: 13 declarations, exit 0, standard axioms. This is a separate stack, no status inherited.

Let K=6k, C=z+t, B=x-y, D=z-t and a be the GGK positive Pell parameter. The equations are aC=K(B²+12k²) and D²=KC+K²+B²+a.

**New restriction.** For a primitive collision, if q is coprime to 6 and divides C, K and a, then q² divides k. Proof: if a prime p|q divides the norm B²+12k², then p|k, B and D; p|C as well, so p divides all four roots since p does not divide 2. This contradicts primitivity. Thus q is coprime to the norm. Since q² divides aC, coprime cancellation proves q²|K and then q²|k.

For positive parameters k<=T and a<=A, the distinct pairs witnessed by some q in [G,2G) pack into a box with dimensions G, floor(T/G²), floor(A/G). The exact finite bound is G floor(T/G²) floor(A/G). It applies to varying q, not just a fixed divisor. Sum over dyadic G,2G,... to get O(T A/G²)=O(T³/G²) when A=O(T²). Combining with the published uniform Pell fiber estimate costs M^epsilon. This supplies a new power-saving sector even when the original g is large. The primitive condition is bridged from actual roots; no inference from coprimality of a alone.

**Remaining wall.** For primitive large g and small common coefficient divisor coprime to 6, the above does not give a count. The Euler/Binet seed and modular Pell orbits from parent README have g=2n and a=12(n²+3) for n coprime to 3; any common divisor of g and a divides 36. Thus large g does not force large q. This falsifies a uniform assumption that the new sector covers all large-gcd collisions; it does not refute a height-sensitive count at M~T^7. Need a different mechanism for that residual sector. No improvement to 4/7 claimed; priority unverified; AI-assisted.

Reference: GGK, https://arxiv.org/html/2602.08807v2#S7. The certified corrected equation and divisor count are credited to the parent. Written dyadic summation and use of published analytic fiber estimate are outside the Lean closure.
