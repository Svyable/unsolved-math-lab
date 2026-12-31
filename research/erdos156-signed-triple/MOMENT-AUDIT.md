# Independent audit: signed moment obstruction for maximal Sidon and B_h sets

Date: 2026-12-12. Status: written mathematics audited independently; this document is not a Lean certificate and makes no priority claim. Its claims must not inherit the status of any separately compiled module.

## 1. Verdict on the original #156 statement

The original argument is sound under the following convention:

- A is a nonempty subset of the integer interval [1,N].
- All unordered two-term sums, including repeated summands, are distinct.
- A is inclusion-maximal with this property inside [1,N].
- N >= 100 and m = |A|.

Then

    4000 (N - 2 m^2) < 1999 max(2N, m^3)

follows from a valid total variation separation argument. Ordinary integer/real subtraction is essential; this is not truncated natural subtraction. The asymptotic coefficient 4000/1999 is correct. No sieve, density assumption, or unresolved number-theory input is hidden in the written argument.

A rational terminal contradiction alone certifies neither the signed-sum moment identity, the probability comparison, nor the Sidon insertion classification.

## 2. Exact insertion classification and sharper exceptions

If x outside A cannot be inserted, the only possible nontrivial new pair-sum collisions are

    x + a = b + c, or 2x = b + c,

with a,b,c in A. Collisions x+a=x+b are trivial, as are 2x=x+a unless x=a. In the second displayed case b != c, since otherwise x=b belongs to A.

Intersect the following union with [1,N]:

    E = {2b-a : a,b in A}
        union {(b+c)/2 : b,c in A, b<c, b+c even}.

A is already contained in the first set (take a=b), so no extra m term is necessary. Thus

    |E| <= m^2 + m(m-1)/2 = (3m^2-m)/2.

Outside E, maximality gives x=b+c-a with b != c. Swapping b,c supplies two distinct ordered representations.

For m>=2, one can omit A from the exception set altogether: every x in A has exactly 2m-1 ordered representations x=b+c-a by the Sidon property. That gives a bad-position count of at most 3m(m-1)/2, but the simpler bound above avoids a separate m>=2 lemma.

## 3. Signed-sum fourth moments

Let X1,X2,X3 be independent copies of a variable X, with variance v and fourth central moment k. Put Y=X1+X2-X3 and mu=E Y=E X. Expansion and centering give

    V := Var Y = 3v,
    K := E (Y-mu)^4 = 3k + 18v^2.

Since k>=v^2, by Cauchy-Schwarz or nonnegativity of the variance of (X-E X)^2,

    3K >= 7V^2.

Signs do not change this expression. Independence and centering annihilate every monomial with a singly occurring variable.

More generally, independent centered variables of variances v_i and fourth moments k_i, with arbitrary plus/minus signs, satisfy

    Var S = sum_i v_i,
    E S^4 = sum_i k_i + 6 sum_{i<j} v_i v_j
            >= 3 (sum_i v_i)^2 - 2 sum_i v_i^2.

Equal variances imply

    E S^4 >= (3-2/r) Var(S)^2

for r summands. Thus equal variance, rather than identical distribution, is the actual sufficient condition behind the kurtosis barrier. Independence and fourth-moment existence remain essential.

## 4. Stronger single-polynomial witness

Define

    P(z) = z^4 - (7/18) z^2 + 7/432.

The signed moment inequality gives

    E P(Y-mu) >= (7/3)(V - 1/12)^2 >= 0.

This replaces separate lower-variance and upper-fourth-moment tests with one certificate.

Let U_N be uniform on {1/N,...,1}. Its mean is u=(N+1)/(2N), variance is v_N=(N^2-1)/(12N^2), third central moment is zero, and fourth central moment is k_N=(N^2-1)(3N^2-7)/(240N^4). Hence

    E P(U_N-u)
      = -1/270 - 1/(108N^2) + 7/(240N^4)
      <= -1/270                                      (N>=2).

For d=mu-u, symmetry and expansion give

    E P(U_N-mu)
      = E P(U_N-u) + (6v_N-7/18)d^2 + d^4
      <= -1/270 + d^2/9 + d^4.

Suppose dTV(Law(Y),Law(U_N)) <= delta=1/1200, using the sup-event normalization, one half the L1 distance. Both laws have support in [-1,2], so

    |d| <= 3 delta = 1/400.

For N>=100, u lies in [1/2,101/200], and every common support point satisfies

    |y-mu| < 377/250 = 1.508.

Writing t=z^2, the minimum of t^2-(7/18)t is attained at t=7/36. Its maximum over 0<=t<=(377/250)^2 is attained at the right endpoint. Therefore the oscillation of P on this support is at most

    (377/250)^4 - (7/18)(377/250)^2 + 49/1296
      = 342099821449/79101562500
      < 13/3.

The total variation comparison yields

    E P(Y-mu) - E P(U_N-mu) <= 13/3600.

But the left-hand side is at least

    1/270 - 1/(9*400^2) - 1/400^4 > 13/3600,

with exact positive difference

    63519973/691200000000.

Contradiction. Hence dTV > 1/1200. This improves the previous 1/2000 separation.

## 5. Finite Sidon and asymptotic conclusions

For X uniform on A/N, the mass of Y at x/N is the number of ordered triples b+c-a=x divided by m^3. Outside E it is at least 2/m^3. The overlap formula gives

    1-dTV >= (N-|E|) min(1/N,2/m^3).

The left-hand side is <1199/1200. Multiplying by max(2N,m^3) yields

    2400(N-|E|) < 1199 max(2N,m^3).

Thus two convenient consequences are

    2400(N-2m^2) < 1199 max(2N,m^3),

and

    1200(2N-3m^2+m) < 1199 max(2N,m^3).

The asymptotic consequence is

    liminf_{N->infinity} M(N)^3/N >= 2400/1199 > 4000/1999 > 2,

where M(N) denotes the least cardinality of a maximal strong Sidon set in [1,N].

For any subsequence along which m^3/N remains bounded, m^2/N tends to zero. Divide the finite inequality by N and take a convergent subsequence. Any limit below 2400/1199 contradicts that inequality. Unbounded subsequences cannot lower the liminf. This needs no upper-bound theorem for M(N).

## 6. Complete written B_h bridge: certification remains separate

Fix h>=2. A strong B_h set has unique unordered h-term sums, repetitions permitted. Let A be a nonempty maximal B_h subset of [1,N], m=|A|, r=2h-1, and K_h=h!(h-1)!.

### 6.1 Collision classification

A new nontrivial h-sum collision involving x, after orienting and cancelling common occurrences of x, has form

    qx = sum_{j=1}^{h-k} b_j - sum_{i=1}^{h-k-q} a_i,
    1<=q<=h, 0<=k<=h-q.

The two original multiplicities of x cannot coincide. If they did, cancellation would give a nontrivial old B_j collision; B_h implies B_j for j<=h by padding with a fixed member of nonempty A.

The unique generic case q=1,k=0 has 2h-1 old entries. Every other case has at most 2h-2 old entries and hence determines at most m^(2h-2) candidate integer points. The number of these nongeneric pairs (q,k) is h(h+1)/2-1.

In the generic case, repetitions within the h-tuple or within the (h-1)-tuple account for at most

    [choose(h,2)+choose(h-1,2)] m^(2h-2)
      = (h-1)^2 m^(2h-2)

points, by identifying one repeated pair of positions. Including A itself gives an exceptional set of size at most

    C_h m^(r-1), where C_h=h(h+1)/2+(h-1)^2.

Outside this exception set, each tuple is internally distinct. Independent permutations of its h plus entries and h-1 minus entries yield K_h ordered representations.

### 6.2 Moment and TV transfer

For r independent copies of X uniform on A/N, with h plus signs and h-1 minus signs, Y has mean E X and support [-(h-1),h]. The equal-variance inequality gives

    E(Y-EY)^4 >= (3-2/r) Var(Y)^2 >= (7/3) Var(Y)^2.

The same polynomial P therefore has nonnegative expectation.

Put D_h=1000h^4. If dTV(Y,U_N)<=1/D_h, comparison of first moments gives

    |d| <= (2h-1)/D_h <= 1/(500h^3) <= 1/4000.

For N>=100 the centered common support lies in [-h,h]. The oscillation of P there is at most

    h^4 - (7/18)h^2 + 49/1296 < 2h^4.

Thus the total variation expectation error is at most 2/1000. But

    -E P(U_N-EY)
      >= 1/270 - 1/(9*4000^2) - 1/4000^4
      > 2/1000.

Contradiction. Hence dTV(Y,U_N)>1/D_h.

### 6.3 Explicit results

The coverage/overlap comparison gives

    D_h K_h (N-C_h m^(r-1))
      < (D_h-1) max(K_h N,m^r).

Consequently,

    liminf_{N->infinity} M_h(N)^(2h-1)/N
      >= K_h D_h/(D_h-1) > h!(h-1)!.

This is a complete written proof, not a verified Lean theorem. The multiset collision classification, factorial multiplicity count, moments, TV comparison and limit assembly must each cross the certification boundary explicitly.

## 7. Lean abstraction with no natural cutoff parameter

A useful rational core needs no N. Let p,q be normalized nonnegative laws on one finite rational support y_i. Put

    mu = sum_i p_i y_i, u = sum_i q_i y_i, d=mu-u.

Require the following explicit certificate inputs:

1. 3 E_p[(y-mu)^4] >= 7(E_p[(y-mu)^2])^2.
2. E_q[(y-u)^3]=0.
3. E_q[(y-u)^2]<=1/12.
4. E_q[P(y-u)]<=-1/270.
5. Every y_i lies in [-1,2].
6. u lies in [1/2,101/200].

Then dTV(p,q)>1/1200 follows by the polynomial proof above. Its conclusion is an unconditional implication from the named finite certificate inputs; it does not certify that a particular grid or Sidon set satisfies them.

The reference-grid adapter separately proves inputs 2,3,4,6 for N>=100, including finite power-sum identities. The signed convolution adapter separately proves input 1. The combinatorial insertion and coverage adapter remains separate again.

An even smaller terminal theorem may take E_p P>=0, E_q P<=-1/270+1/(9*400^2)+1/400^4, and oscillation P<=13/3 directly. Do not report this terminal implication as the full Sidon theorem.

For any bounded f with values in [a,b], the finite TV lemma is

    |E_p f-E_q f| <= (b-a) dTV(p,q).

One elementary proof centers f at (a+b)/2, uses sum_i(p_i-q_i)=0, and applies the triangle inequality termwise. This makes the TV convention and factor of two explicit.

## 8. Falsifiers and boundary issues

1. Remove independence: X1=X2=X3=U_N gives Y=U_N, whose kurtosis is below 7/3.
2. Retain independence but drop equal variance: X1=U_N, X2=X3=0 constants again gives Y=U_N.
3. Drop maximality: a sparse strong Sidon set satisfies the moment identity without covering the interval.
4. Replace strong Sidon by a convention excluding diagonal sums: insertion classification must be proved anew.
5. Confuse TV with full L1 distance: comparison constants change by a factor of two.
6. Use truncated natural subtraction in the finite inequality: the algebraic statement changes.
7. Use a reference law with mean/symmetric moments assumed rather than proved: retain those as visible hypotheses.
8. Constant/degenerate X still satisfies the moment polynomial inequality, but cannot be close to the uniform reference law; no division by its variance is needed.

## 9. Literature check: bounded search, not priority certification

Read the following primary research pages and original manuscript:

- https://erdosproblems.ai/wiki/research/erdos_156/foundations/lower_bound (updated Sep 24) gives the existing exact counting bound N<=(m^3+m)/2. The base leading coefficient 2 is therefore prior art. The page contains no moment obstruction.
- https://hexagonmath.org/2611.00767v1 (Nov 21, 2026), Howe, Huffman, Kohlmeyer, Kruer: O(N^(1/3)) upper-bound manuscript, CC BY 4.0, with its own cited Lean bridge. It does not establish priority of the lower coefficient derived here.
- Ruzsa, A small maximal Sidon set, Ramanujan Journal 2 (1998), 55-58, DOI https://doi.org/10.1023/A:1009757824153, is the source trail for the older logarithmic upper bound.

Searches for maximal Sidon fourth moments, signed convolution, and leading lower constants did not locate an identical statement. These searches do not establish exhaustive novelty or a best-known bound. No source proof or code was copied in this derivation.
