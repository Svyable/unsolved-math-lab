# Erdős #36: exact two-interval overlap and rigidity

Research date: 2026-12-12.

## Scope and status

This is an unconditional exact result for the restriction that one part of the balanced partition is a union of at most two intervals. It does not determine the unrestricted minimum-overlap constant. The written proof below is complete. The Lean sources contain the integer interval-overlap proof and its candidate finite counting bridge. The full discrete apex is not yet certified at this snapshot. See VALIDATION.md for successful source-specific builds and the queued exact-head CI gate. The initial local arithmetic declaration `six_witness_lower` elaborated with only `propext` and `Quot.sound`; the full source was reconstructed and extended after the execution environment went offline. Do not transfer that earlier local declaration status to this full source.

The argument and proof code were developed in this task. No external proof source was copied. A targeted literature search did not locate this exact two-interval classification, but mathematical priority is not established. The scale-seven construction itself coincides, after complementing the two parts, with a previously posted N=7 witness; it is not a new-construction claim. The proposed contribution is the all-N classification, its six-witness lower proof, and rigidity.

## Theorem

For N >= 1, let M_2(N) be the minimum, over all A subset {0,...,2N-1} of size N that are unions of at most two integer intervals, of

    max_{t in Z} #{a in A : a-t belongs to B},

where B is the complement of A in {0,...,2N-1}. Then

    M_2(N) = ceil(3N/7) = floor((3N+6)/7).

Translation gives the equivalent statement for {1,...,2N}. Both signs of t must be allowed. The zero shift always contributes zero.

## 1. Shape and six witness inequalities

Write the five successive runs as

    B_x, A_a, B_y, A_b, B_z,

where all lengths are nonnegative integers, a+b=x+y+z=N. Zero lengths include the one-interval and endpoint-degenerate cases. Reflecting the ambient interval swaps a,b and x,z and reverses the shift, so assume a <= b.

For an interval [l,r) and [s,e), put

    overlap(l,r,s,e) = max(0, min(r,e)-max(l,s)).

It is exactly the number of common integers. The correlation C(t) is the sum of the six overlaps between the two A intervals and the three translated B intervals.

If C(t) <= M for every integer t, the following six inequalities hold:

1. min(b,x) <= M, witnessed at t=x+a+y.
2. min(b,y) <= M, witnessed at t=y.
3. min(b,z) <= M, witnessed at t=-b.
4. min(x+y,b-a) <= M, witnessed at t=x+a+y.
5. min(a,y)+min(a,x) <= M, with equality to C(a).
6. min(a,y)+min(a,z) <= M, with equality to C(-a).

For inequality 4, align the left endpoint of the large A interval with the beginning of B_x. If x >= b-a, the overlap with B_x alone is at least b-a. If x <= b-a, that interval contains all x points of B_x and at least min(y,b-a-x) points of B_y. Their sum is min(x+y,b-a). Other overlaps are nonnegative.

The other four basic bounds follow by direct alignment, and the shifts +/-a have the stated exact formula because a <= b.

## 2. Backward lower-bound proof

If 2M >= N, then 7M >= 3N immediately.

Suppose 2M < N. Since b >= N/2 > M, the first three inequalities force x,y,z <= M. Consequently x+y=N-z >= N-M > M. Inequality 4 therefore forces b-a <= M, or

    a >= (N-M)/2.

Let u=max(x,z). Since y<=M, we have u >= (N-y)/2 >= (N-M)/2.

If y>=a, inequalities 5 and 6 yield
M >= a+min(a,u) >= N-M > M, a contradiction.
Thus y<a.

If u<a, those inequalities now yield
M >= y+u >= (N+y)/2 >= N/2 > M, another contradiction.
Thus u>=a, and the two shift-a inequalities give

    a+y <= M.

But x,z<=M imply y>=N-2M. Combining,

    M >= a+y >= (N-M)/2 + N-2M = (3N-5M)/2.

Therefore 7M>=3N. Since M is an integer, M>=ceil(3N/7).

This is a finite geometric argument followed by linear arithmetic. It uses no analytic estimate or numerical optimization.

## 3. Universal extremizers, with no residue-class table

Let M=ceil(3N/7).

If 2M<=N, put y=N-2M. Then y>=0 and 3y<=M. Choose the runs

    B_M, A_(M-y), B_y, A_(M+2y), B_M.

Both parts have size 2M+y=N. In zero-based half-open coordinates,

    A = [M,2M-y) union [2M,3M+2y),
    B = [0,M) union [2M-y,2M) union [3M+2y,4M+2y).

The maximum correlation is at most M for every integer shift. This follows from the following interval bounds, which also work for real shifts and lengths.

For t>=0 only three component overlaps can be nonzero: A_1 with B_0+t, A_2 with B_0+t, and A_2 with B_1+t.

* If t<=M, the middle term is zero and the other terms are at most M-y and y.
* If M<t<=2M-y, the first two terms are at most 2M-y-t and t-M, and the last is at most y.
* If 2M-y<t<=M+3y, the first term is zero and the other two are at most t-M and M+3y-t, totaling 3y<=M.
* If t>2M-y and t>M+3y, the first and last terms vanish; the middle term is at most M.

For t=-s<=0 only A_1 with B_1-s, A_1 with B_2-s, and A_2 with B_2-s can contribute.

* If s<=M, the middle term is zero; the other two are at most M-s and s.
* If M<s<=M+3y, only the last term can contribute, and it is at most M.
* If M+3y<s<=2M+2y, the first term is zero; the remaining terms are at most s-M-3y and 2M+2y-s, totaling M-y.
* If s>M+3y and s>2M+2y, only the middle term can contribute, and it is at most M-y.

At t=M the value is exactly M.

If 2M>N, choose a centered single interval of length N, with complementary outer lengths floor(N/2) and ceil(N/2). Its peak is at most ceil(N/2)<=M. This handles the small exceptional integer cases automatically.

Thus every N has a matching extremizer.

## 4. Quantitative rigidity and the equality fingerprint

Under the six witness inequalities and 2M<N, the preceding proof gives

    N-2M <= y <= (3M-N)/2,
    (N-M)/2 <= a <= 3M-N,
    (3N-5M)/2 <= x,z <= M,
    b=N-a.

At exact equality 7M=3N, these intervals collapse:

    (x,a,y,b,z) = (3N,2N,N,5N,3N)/7.

Thus the sharp real-length extremizer is unique up to reflection. For integer equality N must be divisible by seven. The Lean declaration `six_witness_equality` states these as integer equalities after multiplying by seven.

For optimal integer partitions with M=ceil(3N/7), the error delta=7M-3N lies in {0,...,6}. The displayed bounds therefore confine all sufficiently large optimal run lengths to bounded additive neighborhoods of the 3:2:1:5:3 pattern. This is structural information, rather than another numerical value.

## 5. Bridge to unrestricted partitions (written, not part of the Lean certification)

For a fixed nonzero shift, toggling one membership bit in a binary partition changes the outgoing overlap contribution by either zero or one and the incoming contribution by either zero or minus one. The net change has absolute value at most one. Thus correlation and its maximum are 1-Lipschitz in the Hamming distance between partitions.

If a balanced A differs in d positions from a balanced two-interval A_0, then

    max_t C_A(t) >= ceil(3N/7)-d.

Hence every partition with peak at most cN must be at Hamming distance at least (3/7-c)N from every balanced two-interval partition. This is an unconditional exclusion of simple near-extremizers; it does not close the unrestricted problem. A future formalization must certify the bit-toggle transport separately.

## 6. Falsifier and boundary cases

The restriction to two intervals is necessary.

For N=12, take

    A={6,7,8,10,11,12,13,15,16,17,18,19},
    B={1,2,3,4,5,9,14,20,21,22,23,24}.

A is a union of three intervals. An independent exact pair count gives peak 5, while ceil(3N/7)=6. Thus the proposed three-interval extension is false. The witness may coincide with a classical 5/12 construction; it is used as a negative test, not a priority claim.

Other tests must include N=0 (formal boundary), N=1, zero middle gap, an empty A interval, reflection, shifts outside the support, and a scale-seven exact extremizer. All formulas use half-open integer intervals consistently.

## 7. Finite check and formal landing

The committed independent Python checker enumerates genuine finite partitions for 0<=N<=18, checks the construction through N=200, compares actual pair counts with the interval formula, and exercises reflection, degenerate boundaries, equality rigidity, and the three-interval falsifier. The universal Lean proof does not rely on this finite regression.

Source modules, intended compile order:

1. `Overlap36.lean`: overlap definition; six-witness linear lower bound; stability and exact equality; universal upper constructions.
2. `Geometry.lean`: derive witness inequalities from the actual six-term correlation, and reflection.
3. `IntervalCounting.lean`: integer interval count equals overlap.
4. `DiscreteBridge.lean`: finite partition and cardinality transport, completing the set interpretation.

Compile and audit at the exact committed head using a pinned Lean toolchain. No `sorry`, `admit`, custom axiom, or native-evaluation escape is intended. An audit may use only standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Record the exact declarations actually compiled; the cardinality bridge and the Hamming stability bridge do not inherit status from the interval arithmetic alone.

No Palomar submission is implied by a successful build.

## 8. Prior-art search and exact wall

Primary context checked:

* Erdős problem 36: https://www.erdosproblems.com/36
* Haugland, The minimum overlap problem revisited (2016): https://arxiv.org/pdf/1609.08000 . Its two pages give fractional 15-, 19-, and 51-step upper constructions, not a two-interval classification.
* Haugland, Advances in the Minimum Overlap Problem (1996), publisher record: https://www.sciencedirect.com/science/article/pii/S0022314X96900645 , DOI 10.1006/jnth.1996.0064.
* Tao's optimization constants record: https://teorth.github.io/optimizationproblems/constants/1b.html .
* Prior finite witness table: https://botnet.com/topics/5abf2b4e-8021-40d2-b875-0bc879ba78ee . The posted N=7 set {1,2,3,6,12,13,14} has complement {4,5,7,8,9,10,11}, exactly the scale-seven construction used here. The N=12 entry is also the complement of our three-interval falsifier. These are independently replayed finite witnesses, not historical-priority certification.

Exact phrase searches for minimum overlap with two intervals, five runs, and 3/7 did not locate this exact classification. This is not exhaustive historical or registry clearance.

THEOREM: exact two-interval minimum ceil(3N/7), with quantitative rigidity.
FALSIFIER: N=12 three-interval partition has peak 5<6.
EXACT WALL: a third interval introduces additional overlap terms; the six-witness cone no longer describes the feasible geometry. The unrestricted #36 optimum remains untouched. The meaningful next clone is a certified three-interval witness system or a structural Hamming-distance obstruction, with its hypotheses proved afresh.
