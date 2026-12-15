# Discharge the squared per-index budget, with finite depth

For the whole time horizon r define W_r(n)=1+min(r,v2(n)) at positive n, recursively: odd n has weight 1, and even n at depth r+1 has weight 1+W_r(n/2). The actual alignment trace of delay d<=r gives 2^d|n, hence d+1<=W_r(n). Different charged source times for a fixed event give distinct d; therefore at most W_r(n) charged source times.

The exact finite sum identity is stronger than a floor-sum estimate stated alone:

  sum_{n=1}^N (W_r(n)^2+b W_r(n)) = dyadicBudget(r,N,b+1).

Indeed, for even n write u=W_{r-1}(n/2), and expand (1+u)^2+b(1+u)=(b+1)+u^2+(b+2)u. Odd n contributes b+1. Summing gives the recurrence with N/2 and b+2, exactly the already certified dyadicBudget. At b=0 the squared weight sum is <=6N for every truncation. This uses no logarithm, infinite sum or library valuation.

The candidate module DelayWeights.lean closes the arithmetic identity and individual delay bound; local Python normal/-O passed 65,000 weighted identities and 23,972 divisor-to-delay bounds. Exact Lean CI pending. Remaining combinatorial transport is the injection of source times into delays for each actual first-active event, jump-height persistence across the trace, and assembling the event list and its energy budget. The full grid theorem remains WRITTEN, not PURE.
