# Sparse reservations: height-efficient adversarial covering

**Status:** written proof, self-checked, not independently refereed or Lean-verified. No solution or priority claim. No numerical computation is used. Follow-up to [SURVIVOR-ADAPTIVE-COVERING.md](SURVIVOR-ADAPTIVE-COVERING.md). The purpose is to test the proposed height-sensitive attack by eliminating the unnecessarily expensive common maximum phase at all covering primes.

## 1. Statement

Fix a real constant B>=2. For all sufficiently large integers k (depending on B), write K=k+1, y=ceil(B sqrt(k)), w=4K, r=floor(log(k+2)), and
    d=d_{k-1}(y)=(1/4) product_{3<=p<=y}(1-(1+min(k-1,(p^2-1)/2))/p^2).
There is a genuine k-element positive integer seed A with all pair sums, including diagonals, squarefree, and maximum M, such that
    exp(c_B sqrt(k)) <= M <= 2 ceil(exp(c_B sqrt(k))),
    gap(A)>H=floor((k-1)r/d).
Here c_B is a sufficiently large fixed constant depending only on B. All offsets 1..H are eliminated by primes either <=y or in a single band (P,2P], where P=max(w+1,ceil(sqrt(2H+2))). The covering primes in this band are distinct, and each nonmaximum seed element is prescribed at at most r of them. No congruence condition at these primes is imposed on M in advance.

In particular H=Theta(k log k/d), and log M=Theta_B(sqrt(k)). This is the same asymptotic height band as the hard regime identified previously, but the constant c_B is not shown small enough to put these examples below any particular sufficient height threshold from the upper bound. Nor is H comparable to M^theta for any fixed positive theta; indeed log H=O_B(sqrt(k)/log k).

## 2. Choose the small-prime pattern and maximum

At each odd prime p<=y choose a nonzero opposite-free profile T_p of size min(k-1,(p^2-1)/2). At 2 use class 1 mod 4. The resulting periodic legal pattern S has period W=4 product_{3<=p<=y} p^2 and density d.

Use the periodic legal-start counting lemma in SURVIVOR-ADAPTIVE-COVERING: if a nonempty periodic set has density d, there is a member X0 whose next H integers contain at most ceil(dH) members. (Proof: average distances to the ceil(dH)-th successor over a period.) Let J be the surviving offsets from this phase. Then |J|<= (k-1)r.

Choose k-1 rows of small-prime residues surjective in every column T_p, all with residue 1 mod 4. The intended maximum's small-prime tuple is X0 mod W. Since X0 is legal for T_p, the tuple is nonzero at odd primes and its negative is absent from T_p. Thus every pair of these k rows is compatible at all small primes, including diagonals.

Let N=ceil(exp(c_B sqrt(k))). First realize the maximum M in (N,2N] with M congruent to X0 mod W and squarefree. This is possible: the progression contains at least N/W-1 integers, and the number divisible by any p^2 for p>y is at most
    (N/W) sum_{p>y} p^-2 + sqrt(2N).
No p<=y divides M by its square. Since W=exp(O_B(sqrt(k))) and sum_{p>y} p^-2<=1/y, choosing c_B sufficiently large makes the remaining count positive. M is odd, hence 2M is squarefree. The value of M is now fixed, before selecting any covering primes.

## 3. Assign distinct tail primes and reserve future constraints

Partition J into k-1 sets J_i, each of size <=r. For each j in J select a distinct prime p_j in (P,2P], where P=max(w+1,ceil(sqrt(2H+2))), with p_j^2 not dividing M+j. This selection is possible for large k: Chebyshev/PNT give log(1/d)=Theta_B(sqrt(k)/log k), since the primes in (sqrt(k)/2,sqrt(k)] contribute a constant loss each, and an upper bound follows by splitting at sqrt(2K) and partial summation. Thus log H=Theta_B(sqrt(k)/log k), P grows faster than any power of k, and log P=Theta_B(sqrt(k)/log k). For a fixed j the number of primes in that band whose squares divide M+j is at most log(M+H)/(2 log P)=O_B(log k) (constant may depend on c_B). The number of primes in the band exceeds |J|+O_B(log k), so greedy distinct selection works.

For row i prescribe
    a_i = -M-j mod p_j^2      (j in J_i).
This residue is nonzero by construction, and it is not opposite to M because 0<j<=H<p_j^2. Define the reservation at p_j to forbid the residue M+j for every other row before i is realized. Since all p_j are distinct, at each prime there is at most one future reservation, regardless of how many offsets are being covered in total.

The key height estimate is the row modulus
    Q_i=W product_{j in J_i} p_j^2.
Uniformly in i,
    log Q_i <= log W + 2 r log(2P) = O_B(sqrt(k)).
There is no product over all covering primes in any individual row. This estimate is independent of c_B and of the actual M chosen above.

## 4. Realize all rows below the already fixed maximum

Inductively construct distinct a_1,...,a_{k-1} in [1,M-1], with the specified small-prime and assigned-prime residues, maintaining squarefree sums including diagonals with M and with all already realized rows. Also maintain every reservation for a future row: all existing nonmaximum rows avoid M+j mod p_j^2 at future assigned primes. M itself automatically avoids that residue because j is nonzero mod p_j^2.

At step i, write D_i^old={M,a_1,...,a_{i-1}}, of size i. Impose the prescribed single CRT class modulo Q_i. At p<=y it passes all local tests by compatibility of the small-prime tuples. At each current assigned prime p_j it passes the diagonal and the M sum, and every earlier sum passes because earlier rows respected the reservation at p_j.

At every odd prime p>y not dividing Q_i use the forbidden set
    {0} union {-a mod p^2:a in D_i^old}
    union {M+j mod p_j^2 if p=p_j belongs to a future row}.
Its size f_p is <=1+i+1<=k+1=K. There are no future reservations at primes <=w. Since y>=sqrt(2K) for all sufficiently large k, f_p/p^2<1/2 on the medium range y<p<=w. All moduli there are coprime to Q_i.

We can use the original Theorem G Bonferroni interval estimate, with Q_i in place of W, medium primes y<p<=w, and K as the uniform forbidden-set size. For clarity, here are all needed estimates. Let I=(0,M-1], h=M-1, g_p=f_p/p^2 on the medium range, Pi=product(1-g_p), lambda=sum g_p, and m the least odd integer >=e^2 lambda+3. Put R=sum_{j=0}^{m+1}(sum f_p)^j/j!. Then the lower medium survivor count in the CRT class is >=(7/8) h Pi/Q_i-R. For any tail prime ell>w not dividing Q_i and any specified forbidden class mod ell^2, the even Bonferroni estimate gives <=(9/8) h Pi/(Q_i ell^2)+R. This is the same CRT estimate under an additional coprime prime-square condition as in the pinned proof; no new interval-counting lemma is used.

For Q_i ell^2<=h, sum these conditioned estimates. There are <=sqrt(h) such primes, and K sum_{ell>w} ell^-2<=1/4. For Q_i ell^2>h, each of the <=K forbidden classes contributes at most one candidate. Every actual violation has ell<=sqrt(2M) for large k: ordinary violations entail ell^2|x or ell^2|x+a with 1<=x<M and a<=M; future reservations entail ell^2 | (M+j-x), which is positive and <=M+H<=2M. Primes dividing Q_i are not included in either tail sum; their tests already passed and no other reservation occurs there.

Subtracting gives at least
    (19/32) h Pi/Q_i - R - K R sqrt(h) - K sqrt(2M)
survivors (7/8-9/32=19/32). The medium estimates are uniform: lambda=O_B(sqrt(k)/log k), log(1/Pi)<=2lambda, sum f_p<=4K^2, and log R=O_B(sqrt(k)), as in Theorem G. Also log Q_i=O_B(sqrt(k)) by section 3, independently of c_B. Therefore for a fixed sufficiently large choice of c_B the displayed count exceeds k for every i, since h>=M/2 and the main term grows like M exp(-O_B(sqrt(k))) while the errors are <=sqrt(M) exp(O_B(sqrt(k))). Exclude the at most i-1 earlier elements to guarantee distinctness. This completes the induction.

All pair sums including diagonals are now squarefree, and M is the maximum by construction. This argument does not apply Theorem G as a next-term existence statement below the maximum; it repeats its counting estimate in the actual window (0,M-1], tracking the different tail cutoff and future reservation classes explicitly.

## 5. Verify the gap

For j in [1,H] outside J, M+j fails the small-prime sieve defined by the original T_p and the mod-4 class. The realized nonmaximum rows are surjective onto every T_p, so that failure is a genuine failure for A. For j in J_i, the assigned prime gives
    p_j^2 | M+j+a_i.
Thus no integer in (M,M+H] is a legal next term. The full seed can have additional failures elsewhere, which only strengthens this conclusion.

## 6. Relation to the full density

Let d_k be the minimum infinite legal-extension density. Changing k-1 to k costs a bounded multiplicative factor, since the local changes are at most 1/p^2 and the local legal densities are bounded below by a positive absolute constant. Omitting primes p>y costs at most exp(O(K/(y log y))) by partial summation and g_p<=1/2. Hence
    0 <= log(1/d_k)-log(1/d_{k-1}(y))
       <= O(1) + O(K/(y log y)).
For B>=2 the latter asymptotic error is O(sqrt(k)/(B log k)), with an absolute constant as k tends to infinity for each fixed B. Given any fixed epsilon>0, choosing B sufficiently large makes log(1/d) >= (1-epsilon) log(1/d_k) for all sufficiently large k, since log(1/d_k) is Theta(sqrt(k)/log k). Accordingly the same-height-band construction can force
    gap(A) >= c k log k * d_k^(-1+epsilon)
with constants depending on epsilon. This does not assert a full d_k^-1 lower bound with a fixed absolute height constant.

## 7. What changed and what remains

The earlier survivor-adaptive construction forced M=1 simultaneously at essentially every prime in a large tail band, so its log M was comparable to the whole band cutoff. That was an artifact of realizing the entire residue matrix using a common CRT modulus. Sparse row prescriptions plus future-residue avoidance avoid that cost. It is no longer defensible to dismiss all coordinated adversarial coverings merely because unrestricted CRT realizations are tall.

This construction is a lower bound on the achievable gap at height exp(Theta_B(sqrt(k))), not a contradiction to exp(O(sqrt(k)/log k))(1+M^theta), nor to a fixed-fraction count above a sufficiently larger exponential window threshold. In fact M^theta dwarfs H for every fixed theta>0. The constant c_B may place the examples outside the particular remaining height regime of an upper proof. A real upper-bound improvement must use finer information than just the asymptotic order of the seed height, or attack the fixed-fraction discrepancy at longer windows.

No heuristic or finite computation enters the proof. No finite witness is asserted. No Lean modifications or upstream PR.
