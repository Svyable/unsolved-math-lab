# QN-02: Exact minimax decoding from all proper marginals

**Model.** One ideal syndrome measurement on the odd n=2r+1 repetition code (n≥3), with stochastic Pauli-X data errors only. Every proper subset of error sites has the independent Bernoulli(p) law, p∈[0,1/2]. By QN-01 this is exactly the family P_t(x)=Q(x)+t(−1)^(n−|x|), with Q product, q=1−p, and −p^n≤t≤p^(n−1)q. Decoder performance means logical X probability for Pauli correction, or entanglement infidelity for syndrome-conditioned logical-qubit recovery. The decoder is allowed to know p and this family, but not t.

## Formula

Let R₀=Pr[Bin(n,p)≥r+1], A=binom(n−1,r), B=binom(n,r), h=(pq)^r(q−p)/2, and set U=p^(n−1)q if r is even and U=p^n if r is odd. Then the exact minimax infidelity is

    R₀ + A·min(U,h).

Majority decoding alone has worst-case risk R₀+A·U. When h<U, a minimax decoder is majority except on syndromes whose lighter representative has weight r. There, choose the heavier representative with probability A/(2B)=(r+1)/(2n). This randomized correction achieves the same risk for every t. If h≥U, majority is minimax.

## Derivation and lower certificate

The syndrome is the list of adjacent parities. Its fibers are the complementary pairs {x,x̄}, since the kernel of adjacent parity checks is exactly {0^n,1^n}. For odd n the parity terms of the two errors cancel in each pair. Hence the full syndrome histogram, not just all proper physical marginals, is identical across this family. No quantity inferred solely from samples of that fixed syndrome distribution can reveal t.

Write s=(−1)^r t, so the upper end of the s interval is U. Majority error is R₀+A·s by the alternating partial-binomial identity Σ_(j=0)^r (−1)^j binom(n,j)=(−1)^r binom(n−1,r). For each pair, the Q mass of the lighter representative minus that of the heavier is least for weights r,r+1, where it equals 2h. Indeed for p>0 the difference is (pq)^(n/2) times [(q/p)^(n/2−w)−(q/p)^(−(n/2−w))], increasing as the lighter weight w decreases. When p=0 only the zero error occurs. Any gap can change by at most 2|s|, so at the feasible least-favorable point s*=min(U,h) majority is Bayes-optimal, with ties allowed. This gives the claimed lower bound for any universal decoder.

For h<U, switching the correction on a central syndrome changes its contribution to risk by 2(h−s), because the heavier central representative's mass increases by s. There are B central syndromes. Applying the switch independently with probability A/(2B) adds A(h−s) to the majority risk, achieving the lower bound. If h≥U, majority already attains the bound. These are exact primal and lower-bound certificates; no minimax exchange theorem or floating optimization is needed.

### Quantum decoder scope

After a fixed isometric identification of a measured syndrome space with the logical qubit (canonical lighter correction), the unnormalized logical noise is aρ+bXρX, where a,b are the masses of the complementary errors. For any syndrome-conditioned logical-qubit CPTP recovery with Kraus matrices K_j, the entanglement-fidelity contribution is a f_I + b f_X, where f_P=Σ_j |tr(K_j P)|²/4. Pauli Hilbert–Schmidt orthogonality and trace preservation imply f_I+f_X≤1. A randomized I/X correction with identity probability f_I and X probability 1−f_I weakly dominates the given recovery for all a,b≥0. Thus the same optimum holds over these general syndrome-conditioned recoveries. This is not a claim about arbitrary intervening measurements, access to labeled logical outcomes, or noisy syndrome extraction.

## Concrete indistinguishable calibration example

Three data qubits at p=0.45: minimax failure is exactly 0.45; majority can fail at 0.6075. At the adverse endpoint of the family a decoder told the channel instead reaches 0.135 by reversing the central-syndrome corrections. This is a finite mathematical noise model, not a hardware-rate estimate. At p=1/2 the two pure-parity endpoint channels are each perfectly correctable if known, but no recovery using only the common fixed syndrome distribution can guarantee entanglement infidelity below 1/2 on both.

## Prior art and replay

- [Boros–Prékopa](https://pubsonline.informs.org/doi/10.1287/moor.14.2.317) and [Peled–Yadin–Yehudayoff](https://onlinelibrary.wiley.com/doi/10.1002/rsa.20329) develop related Bernoulli marginal/moment extremal problems. The parity family is established in QN-01 as calibration, not as a novelty claim.
- [Fletcher–Shor–Win](https://doi.org/10.1103/PhysRevA.75.012338) cover channel-dependent optimal entanglement-fidelity recovery. [Wagner et al.](https://arxiv.org/abs/2209.09267) and [Zheng et al.](https://arxiv.org/html/2601.22286v1) give syndrome learnability theory with noise-model assumptions. The unrestricted global parity direction here is not assumed to be in their learnable classes. The present calculation supplies an exact robust-decoder optimum for this particular ambiguity set, not a priority claim, a contradiction of those results, or an empirical finding.
- `node minimax-repetition.mjs` independently enumerates every complementary pair and every feasible Bayes breakpoint, comparing the maximum Bayes risk and both endpoint risks of the proposed decoder. It checks 840 exact rational parameter cases (210 in the hedged regime), 1,921 distinct-in-case breakpoints/endpoints, full syndrome invariance at both endpoints, and the numerical example. All masses are scaled BigInts. The derivation above covers arbitrary odd n and real p in the stated range.

Next physics lane: examine ambiguity sets with fewer than n−1 fixed marginals or codes whose logical cosets have multiple errors; the single-parameter proof cannot simply transfer to those settings.
