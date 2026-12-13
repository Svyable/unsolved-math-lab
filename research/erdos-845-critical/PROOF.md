# Critical windows: a backwards finite proof

**Status.** Written unconditional argument. The corresponding finite Lean assembly is implemented but has not returned a complete successful replay. Novelty and priority remain unestablished. The certification boundary is recorded in VERIFICATION.md.

## Shape first

Imagine a short multiplicative interval moving along the positive line. Its smooth numbers change only at isolated events. Each window has one term in every active binary column. Choosing or rejecting those terms produces a cloud of sums.

The cloud contains many different integer points. Most of those points sit near half the total weight. As the window moves from T to 2T, the cloud's center travels roughly T times the number of columns. Its width is only roughly T times the square root of that number. We keep separated clouds and add their point counts.

The difficult interface is that all three objects must be the same objects: the actual arithmetic window, the weights in the concentration identity, and the summands of the final representation. Abstract concentration alone cannot discharge that interface.

## Specification

Fix an odd integer p >= 3 and an integer T >= 1. Put

- A_p = {2^a p^b : a,b are nonnegative integers};
- B_t = A_p intersect [t,pt), for positive integer t;
- k_t = ceil(log_2(pt));
- c_t = sum of the elements of B_t;
- k = k_T and K = k+1;
- q any positive integer with q*q >= K.

We seek a finite set V of different integers such that each n in V is positive, at most 2pTK, and has a representation by distinct elements of A_p whose largest term is strictly less than p times the smallest, with

    T k <= 32 q |V|.

This immediately gives 32q R_p(2pTK) >= Tk. The Lean target uses List Int with Nodup and explicit summand witnesses. Its k is the total recursive integer columnCount p T, specified by its exact power bounds.

## Apex: what the final count needs

It suffices to produce actual centers C and associated lists V_c with four properties:

1. Tk <= 16pTq |C|.
2. Every V_c contains at least 2^k / 2 different represented positive integers.
3. The V_c are pairwise disjoint.
4. All V_c lie at most 2pTK.

Since pT <= 2^k,

    pT |C| <= 2^k |C| <= 2 |V|,
    Tk <= 16pTq |C| <= 32q |V|.

This last combination requires no division, cancellation or positivity lemma. Budget.final_budget expresses it using natural-number multiplication only.

## Obligation 1: actual centers pay for their travel

For every a with 2^a < pt there is exactly one exponent b >= 0 such that

    t <= 2^a p^b < pt.

Take the least b that reaches t. If b > 0, its predecessor lies below t, so the selected term lies below pt; if b = 0, that upper bound is the active-column condition. Strict multiplication by p gives uniqueness.

Thus B_t has k_t elements, with one in each distinct 2-adic valuation class a = 0,...,k_t-1. At t = 2T, the old terms have doubled and one new odd term is present. Consequently

    k_(2T) = k+1,
    c_(2T) >= c_T + Tk.

When t advances to t+1, an old column changes only if its value is exactly t, and then its value becomes pt. Oddness ensures at most one column can have value t. At most one new binary column enters. Hence, for T <= t < 2T,

    0 <= c_(t+1) - c_t <= 4pT.

Set L = 12pTq. Starting at c_T, retain the first later center at distance at least L, and repeat through c_(2T). The overshoot at any selection is at most 4pT. A direct induction on the actual input list gives

    c_(2T) - c_T <= |C| (L + 4pT) <= 16pTq |C|.

This proves Obligation 1. It uses no equidistribution, density assumption or asymptotic estimate.

## Obligation 2: many positive sums near each center

For a finite list of integer weights w_1,...,w_m, enumerate every subset once and write s for its sum and c for the total weight. Pair subsets that differ in one chosen bit. Expanding the two squares and cancelling the cross terms gives the exact identity

    sum_over_subsets (2s-c)^2 = 2^m sum_i w_i^2.

A finite counting inequality then says: if h > 0 and 4 sum_i w_i^2 <= h, at least three quarters of the subset choices satisfy (2s-c)^2 <= h.

For B_t with T <= t <= 2T, every weight is positive and at most 2pT, and m = k_t <= K <= q*q. With R = 4pTq, therefore,

    4 sum_i w_i^2 <= 4K(2pT)^2 <= R^2.

At least three quarters of the choices satisfy |2s-c_t| <= R. Only the empty choice gives zero. Since pT >= 3, k >= 2; subtracting that single zero still leaves at least 2^m / 2 positive choices.

To turn choices into different sums, take the least binary column where two choices disagree. Its coefficient is odd; all later differing columns contribute multiples of twice that column's power of two. The two sums therefore differ modulo 2^m. This proves that all the choices yield different ordinary integers.

The full representation bridge additionally extracts the actual selected sublist. The sublist has distinct smooth terms. Every selected term lies in [t,pt), so any selected u and v satisfy u < pt <= pv. A positive sum makes the selected sublist nonempty.

## Obligation 3: the clouds do not overlap

Each retained value satisfies

    c_t - R <= 2s <= c_t + R.

Selected centers differ by at least L = 12pTq, while 2R = 8pTq < L. If an integer belonged to two retained clouds, twice that integer would belong to two disjoint closed intervals, a contradiction.

Bands.flatMap_nodup combines this cross-band separation with each band's own Nodup proof. Neither condition can replace the other.

## Obligation 4: a common finite universe

Every subset sum is at most the total weight of its window. There are at most K terms, each below pt <= 2pT. Thus

    0 < s <= 2pTK.

This closes the written finite argument.

## Asymptotic consequence and remaining formal work

Choose q = ceil(sqrt(K)). The finite bound supplies order T sqrt(k) represented integers below a number of order pTk. For an arbitrary sufficiently large X, choose T comparable to X/log X with a sufficiently small p-dependent constant, so that 2pT(k+1) <= X. This yields

    R_p(X) >>_p X / sqrt(log X).

The integer finite assembly is in FiniteCount.lean and still awaits a successful complete replay. The real-logarithm comparison, square-root choice, and transfer to every sufficiently large X are written only. A successful finite replay would close the finite theorem; it would not by itself certify the asymptotic Lean statement or establish novelty.

## Falsifiers and kill rules

- Closing the window admits the actual collision 3 = 1+2 inside [1,3].
- For p=2,t=2 the indexed columns [2,2] collide. This falsifies the indexed-code extension to even p; it is not a counterexample to a deduplicated-set theorem.
- Without the energy bound, the central fraction can fail.
- Without positive weights, deleting zero need not delete only one choice.
- A center gap exactly 2R permits a shared boundary point.
- Separated centers do not repair duplicates inside one band.
- Without a bound on actual center jumps, endpoint travel does not pay for the number of selected centers.
- Matching two marginal band counts does not determine their union count.

Kill or relabel the research claim if an exact prior critical-ratio bound is found. Do not promote the formal theorem until its precise declaration returns exit 0 and the transitive axiom audit passes at the reviewed source commit.
