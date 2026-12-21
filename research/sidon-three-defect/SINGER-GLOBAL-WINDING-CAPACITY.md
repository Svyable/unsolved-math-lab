# Global winding capacity: a macroscopic Singer replacement barrier and defect/edit tradeoff

Research supplement to PR #34 at c558634cb6c96b597a6789c4ae102a1c8a195ce7 and the independent endpoint winding argument in PR #33 at 147a120a01679996538e5c8450d4043b6def7fdf. Canonical AGENTS.md main blob 6f3b9eab03dd442afa5014603b950a9f7841450e and this repository's AGENTS.md blob eebab78d37ce71e6f76205db73c878e99fa89ea7 read. No external research. Written proof and local integer replay, not Lean-certified, not a novelty claim or general #30 bound.

## 1. Specification and dependency ledger

Let C be a cyclic Sidon subset of Z/v: every nonzero directed difference occurs at most once. Read it in [0,v-1] at any fixed cut. Put m=|C|>=1, delta=v-1-m(m-1) (the number of missing nonzero directed residues). Let A be ordinary integer Sidon in the same interval, i.e. all positive pair differences are distinct. Write B=A intersect C, P=C minus A, E=A minus C, k=|P|, L=|E|. Assume L>0. Main bounded target: prove uniformly as v->infinity, m^2/v->1,

    4k + delta/L >= (1/5-o(1))m.                         (T)

In particular for a perfect core (delta=0), a single inserted mark anywhere costs k >= (1/20-o(1))m. Dependencies: partial winding involution, two sign capacities by order statistics, injective missing-distance ledger, uniform macroscopic equidistribution. All proved below. This strengthens the endpoint-specific argument in PR #33 and is independent of whether a strict microscopic concentration gap holds. The original unrestricted #30 target and the necessity of the renewal profile for general extremizers are not discharged. The pinned boundary-renewal file was not present at the PR #34 branch ref; its endpoint hypothesis is used only as explicitly quoted in PR #34.

## 2. Exact finite winding capacities

For each x in E and y in C, when y-x mod v is represented in C, write b(y)-a(y)=y-x mod v for its unique ordered pair. Let R_x be the represented y. Then a maps R_x bijectively to itself and is an involution: b-y=a-x mod v, so a(a(y))=y and b(a(y))=b(y). No represented pair has a=b since x is outside C. Every b has at most two preimages because the unordered pair {a,y} is uniquely determined by the modular sum a+y=b+x. Indeed equality of two sums with distinct first summands gives equality of nonzero directed differences, forcing the two pairs to be swaps.

Put j(y)=(a+y-b-x)/v, in {-1,0,1}. The involution preserves j. Let p+,p-,p0 count the represented indices by sign. For p=p+, summing over its invariant subset gives

    sum_{j=1} b = 2 sum_{j=1} y - (v+x)p.

For a sorted core C, let U(p) be the sum of its p largest entries and M(p) the sum of the p smallest entries of the multiset C+C (each core mark duplicated, not the sumset). Since b has multiplicity at most two,

    M(p+) + (v+x)p+ <= 2 U(p+).                         (1)

Reflect C and x through v-1, denoting the corresponding sums by U*, M*. Reflection reverses the winding signs, so

    M*(p-) + (2v-1-x)p- <= 2 U*(p-).                     (2)

These are independent finite capacities, not a probability model. Define P+(x) as the largest p in [0,m] satisfying (1) with p substituted, and P-(x) likewise from (2). Zero is always admissible. Set F(x)=max(0,m-P+(x)-P-(x)). Writing h_x=m-|R_x| for missing indices,

    F(x) <= p0+h_x.                                     (3)

## 3. Couple the winding ledger to actual missing middle slots

A zero-winding represented index gives an ordinary distance collision between {x,y} and {a,b}. The pairs are distinct since x is outside C. At least one of y,a,b is deleted. Charge each such index to one deleted point. A deleted point occurs at most once as y, at most once as a, at most twice as b. For an unrepresented index with y deleted, charge it to y as well: these indices are disjoint from the represented indices so the y-capacity remains one, not two. Therefore

    p0+h_x <= 4k + #{y in B : y-x mod v is missing}.

Summing (3) over inserted x and using ordinary Sidon uniqueness proves the exact certificate

    sum_{x in E} F(x) <= 4k L + delta.                    (4)

For the last step, each missing retained cross pair (x,y) corresponds injectively to its distinct ordinary positive distance |x-y|. Since the missing modular residues are invariant under negation, that integer distance belongs to the missing set. There are at most delta such slots in total, not delta per new mark. This couples every insertion (including middle filling) to a single finite global missing-slot budget. No independence assumption enters.

## 4. Uniform macroscopic capacities for near-perfect cores

For a cyclic interval of length h define X_h(t)=|C intersect [t,t+h-1]|. Counting ordered position pairs gives sum X_h=mh, sum X_h^2<=mh+h(h-1), since each nonzero directed difference is used at most once. Thus

    sum_t (X_h(t)-mh/v)^2 <= (m-1)h+(1-m^2/v)h^2.

When m^2/v->1, the right side is o(v m^2) uniformly for h<=v (use absolute value for the second coefficient). This implies uniform macroscopic equidistribution, without a logarithmic loss assumption on delta: suppose an interval of length h has excess >=epsilon*m along a subsequence. Then h/v<=1-epsilon. Enlarge its length to H=h+floor(epsilon*v/4); at least H-h+1 windows contain the original, each having excess >=3epsilon*m/4 relative to mH/v. This contradicts the variance bound. Deficits reduce to excesses on complementary intervals. Therefore

    sup_{t,h} |X_h(t)-mh/v|=o(m).

The sorted order statistics c_i satisfy c_i/v=i/m+o(1) uniformly in i (the endpoint indexing error 1/m is harmless), by applying this discrepancy to the intervals from the cut to c_i. The same holds for the reflected core. Summing the largest p entries or the smallest p duplicated entries gives uniformly for 1<=p<=m,

    U(p)/v = p - p^2/(2m) + o(p),
    M(p)/v = p^2/(4m) + o(p).

The O(p/m) discretization is included in o(p). Substituting in (1), dividing by p v for p>0, gives

    P+(x) <= (4/5)(1-x/v)m + o(m).
    P-(x) <= (4/5)(x/v)m + o(m).

The latter uses reflection, absorbing 1/v. Both inequalities are also valid for zero capacities with nonnegative errors. The errors are uniform in x and the cut. Hence F(x)>=(1/5-o(1))m uniformly, so (4) gives (T).

## 5. Consequences and concentration

- Perfect cores: for every x in E, k >= (1/20-o(1))m, including middle insertions. Thus every ordinary Sidon set containing all but o(m) points of a perfect cyclic core must be a subset of that core, at matched circumference. The existing endpoint-specific 1/16 bound remains stronger near the endpoints; this proof supplies a positive constant even in the interior, where that bound was vacuous.
- For the two microscopic renewal strips in PR #34, at least one outside point is compulsory by the exact circular mass bound. In combination with either this result or PR #33, O(sqrt(m)) deletion strategies are already excluded; a strict microscopic gap is not necessary for this conclusion.
- Near-perfect cores: if k=o(m), then delta >= (1/5-o(1))m L. In particular L>=c sqrt(m), c>0, forces delta >= (c/5-o(1))m^(3/2). Conversely if delta=o(m L), the macroscopic deletion barrier persists. This is a single shared missing-distance budget across all new marks, not just endpoint internal pairs.
- The exact next gap is to rule out macroscopic replacement, or to constrain arbitrary ordinary Sidon near-extremizers directly. No theorem says that arbitrary near-extremizers are close to a cyclic Sidon core. The strict microscopic concentration gap itself is still unproved, and a different ambient interval is not covered by this matched-modulus argument. The general #30 coefficient is unchanged.

## 6. Verification

Exact local Python 3 replay used fixtures whose complete modular difference tables are checked. All affine images of the six perfect fixtures, all outside insertions, and exhaustive deletion subsets for v<=31 were checked. Partial cyclic cores were all nonempty subsets of the six fixtures, with seeded greedy ordinary Sidon completions. Actual output:

    {'cores': 1686, 'sign capacities': 159676, 'collision floors': 79838, 'valid repairs': 359868}
    {'partial core insertions': 51042, 'partial core edit ledgers': 21139}

See singer-global-winding-replay.py in this directory. All tests use integers; no asymptotic inference is made from enumeration. Neither lean nor lake is on the local PATH. No Lean build, axiom audit, independent proof review or priority claim. No public submission.
