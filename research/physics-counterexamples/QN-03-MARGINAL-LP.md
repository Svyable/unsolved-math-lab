# QN-03: Exact robustness with calibrated low-order marginals

**Model.** Let \(n=2r+1\) and \(0\le p\le 1/2\). One round of stochastic
Pauli-\(X\) errors acts on the \(n\)-qubit repetition code, followed by
ideal syndrome extraction. The complete syndrome histogram is the
same as for iid Bernoulli-\(p\) errors. In addition, every restriction
to at most \(k\) error bits has its iid Bernoulli-\(p\) distribution.
The performance measure is logical entanglement infidelity. This is
an exact finite channel model, not a device claim.

For arbitrary \(1\le k\le n\), the minimax risk has an exact linear
program with only \(r+1\) contrast variables. For \(k=1\) or \(2\), the
program has a closed-form solution and a matching explicit decoder.
For example, with \(n=5\) and \(p=0.30\), the exact pairwise-calibrated
minimax risk is **22.35%**, despite identical complete syndrome
statistics; the iid majority-decoder risk is **16.308%**. All-proper
calibration in [QN-02](QN-02-MINIMAX.md) gives **19.71%** for the same
parameters and loss.

## Reduction for any calibration order

Every syndrome corresponds to a pair \(\{x,\bar x\}\). Let \(w\le r\)
be the weight of its lighter member, put \(m_w=\binom nw\), write
\(q_j=p^j(1-p)^{n-j}\) for the iid probability of one string, and put
\(s_w=q_w+q_{n-w}\). The histogram fixes the total mass of each pair.

For a channel of known law, optimal recovery chooses the more likely
member of each pair and has entanglement infidelity equal to the sum
of the smaller masses. More general CPTP recoveries do not do better:
as shown in QN-02, after the syndrome is extracted the two possible
logical actions are \(I\) and \(X\), and the corresponding two
entanglement fidelities of any fixed correction sum to at most one.
A classical randomization between those two corrections can dominate
its two success probabilities simultaneously. Finite minimax (or LP
duality) allows us to maximize this channel-aware Bayes risk over
compatible laws. The Bayes risk is concave in the law, so averaging
over permutations does not decrease it. A permutation relabels the
syndromes through the same complementary pairs, so the histogram
constraint is preserved.

For an exchangeable law, let \(z_w\) be the lighter-minus-heavier
probability in one pair of type \(w\); \(|z_w|\le s_w\). The Bayes
risk is \((1-L)/2\), where \(L\) is the minimum of
\(\sum_w m_w |z_w|\) under the calibration constraints. For
\(J\subseteq[n]\) use the binary character
\((-1)^{\sum_{i\in J}x_i}\). Its expectation is fixed by the histogram
alone when \(|J|\) is even, because the character is constant on the
pair. Thus **every even-order calibration tier is redundant**, if
all smaller orders and the full histogram are known. Fourier inversion
on each selected set recovers its marginal from these character
means.

For each odd \(j\le k\), define the unnormalized Krawtchouk coefficient

    K_j(w) = Σ_a (-1)^a binom(w,a) binom(n−w,j−a),
    T_j = binom(n,j) (1−2p)^j.

Summing characters over all j-subsets gives precisely the constraints
\(\sum_w m_w K_j(w)z_w=T_j\). By exchangeability these imply the
separate character means and hence the required marginal laws.
Conversely any feasible \(z\) defines an admissible exchangeable
law by the pair masses \((s_w+z_w)/2\) and \((s_w-z_w)/2\).

The exact LP dual is

    L = max_λ [ Σ_j λ_j T_j − Σ_w m_w s_w (|u_w|−1)_+ ],
    u_w = Σ_(j odd≤k) λ_j K_j(w).

Indeed, after introducing multipliers for the equalities, minimizing
over a single signed contrast in \([-s_w,s_w]\) gives
\(-s_w(|u_w|-1)_+\). A maximizing multiplier gives a syndrome decoder
using contrast \(g_w=\operatorname{clip}(u_w,-1,1)\): choose the lighter
error as the correction with probability \((1+g_w)/2\).
Its guarantee holds against **nonsymmetric** noise too. For any
admissible law, average its contrasts within each weight layer; the
result satisfies the constraints, and the decoder's linear payoff is
unchanged. The pointwise inequality \(g_w z_w\ge
u_w z_w-s_w(|u_w|-1)_+\) proves the guarantee; a least-favorable
exchangeable law attains the dual bound on Bayes success.

## Closed form for pairwise calibration

For \(k=1\) or \(2\), there is just \(K_1(w)=a_w=n-2w>0\).
Put \(T=n(1-2p)\). Fill the positive contrast capacity \(m_w s_w\)
from \(w=0\) upward until the weighted sum with weights \(a_w\)
reaches \(T\). Let \(w_*\) be the first crossing index. Explicitly,

    L = Σ_(w<w*) m_w s_w
        + (T − Σ_(w<w*) a_w m_w s_w)/a_(w*),
    minimax infidelity = (1−L)/2.

The proposed law saturates \(z_w=s_w\) before the crossing, uses its
single fractional contrast there, and sets \(z_w=0\) after it. The
multiplier \(\lambda=1/a_{w_*}\) certifies optimality. The robust
recovery is not generally majority: its contrast is
\(g_w=\min(1,a_w/a_{w_*})\). For the \(n=5,p=0.30\) witness the
threshold is \(w_*=1\), so at lighter weight two it chooses the
lighter correction with probability \(2/3\), not 1. At the boundary cases \(p=0\), \(p=1/2\), or an exact capacity crossing in a given
instance, the same closed formula is interpreted literally; no
strict interior assumption is needed.

## Consequence for large repetitions

Let \(R_0=\Pr(\operatorname{Bin}(n,p)>n/2)\) be iid majority infidelity,
and assume \(0<p<1/2\). For every \(k\ge1\) in this model the minimax
risk \(R\) satisfies

    R₀ ≤ R ≤ R₀/(1−2p).

For the upper bound, it suffices to use the pairwise result. The
capacity deficit \(\Delta=\sum_w m_w a_w s_w-T\) equals
\(2\sum_w m_w a_w q_{n-w}\) by the iid marginal calculation. The
least-favorable pairwise law has nonnegative contrasts, so its Bayes
risk is half of the capacity removed. As \(a_w\ge1\), this is at
most \(\Delta/2\). Under the conditional iid upper tail the excess
index \(J=w_{\rm heavy}-(r+1)\) has adjacent mass ratios at most
\(\rho=p/(1-p)\). Thus \(\Pr(J\ge j)\le \rho^j\) by termwise comparison,
which gives \(E(1+2J)\le (1+\rho)/(1-\rho)=1/(1-2p)\).
The lower bound uses admissibility of iid itself. In particular
these calibration-compatible correlations cannot change the iid
error **exponent** at fixed \(p\), even though they can change the
finite-size risk and the optimal correction.

## Replay and literature scope

Run `node marginal-lp.mjs`. Exact breakpoint enumeration independently verifies
the pairwise closed form on 490 rational cases and 222,789 feasible
vertices. For n≤9 it checks the constructed law against every
single and pair marginal and every complete histogram bin. The
Krawtchouk LP is a proof-level reduction for general k, not an
experimental extrapolation from that enumeration.

[Wagner et al.](https://quantum-journal.org/papers/q-2022-09-19-809/) study
Pauli-noise identifiability with structural assumptions; their
[logical-noise paper](https://arxiv.org/abs/2209.09267) is relevant to
learnability of logical channels. These results concern a fixed
ideal syndrome, a specified calibration ambiguity set, and worst-case
loss. No claim of priority, hardware performance, or Lean verification.
