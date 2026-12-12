# QN-04: All proper Pauli marginals and a complete syndrome histogram can hide the entire logical error

**Exact counterexample.** On the five-qubit perfect stabilizer code,
there are four stochastic Pauli laws with the same distribution on
every proper set of physical qubits and the same full, uniform,
ideal syndrome histogram. Each law is perfectly correctable if it
is known. Over these four indistinguishable laws, every common
recovery has worst-case logical entanglement infidelity at least
\(3/4\), and a randomized Pauli recovery attains \(3/4\). The example
works up to \(n-1\) calibrated sites on a single concatenated block
and has a small-marginal-error version with a common correlated
calibration law.

This is a statement about one round of exact stochastic Pauli
noise and ideal stabilizer measurements, not fault-tolerant circuits
or hardware. In the perfectly correctable example the common
marginals are the uniform Pauli law, not low iid noise. Its
small-error variant below is explicitly **not** iid calibration
at orders two and above.

## 1. Affine hiding criterion for general stabilizer codes

Label physical Pauli errors modulo phase by
\(V=\mathbb F_2^{2n}\), with the ordinary binary symplectic pairing
\(\langle\cdot,\cdot\rangle\). The stabilizer label space \(S\) is
isotropic of dimension \(n-K\) for a code with \(K\) logical qubits.
A syndrome records the pairings against a basis of \(S\).
Within a syndrome, errors modulo \(S\) differ by the
\(2K\)-dimensional logical space \(S^\perp/S\). Let
\(L=4^K\) and \(N=2^{n-K}\) be the numbers of logical labels and
syndromes.

Take a subspace \(W\subseteq S^\perp\) of dimension \(r\), disjoint
from \(S\), whose every nonzero word has Pauli support size
greater than a calibration order \(m\). For each \(a\in W^*\), let
\(P_a\) be the uniform law over the affine set
\(\{e:\langle e,w\rangle=a(w)\ \forall w\in W\}\).
Then:

- Every restriction to at most \(m\) sites is uniformly distributed.
  The Fourier transform of an affine uniform law vanishes outside
  \(W\); all nontrivial characters on those sites have weight at
  most \(m\), hence vanish.
- The full syndrome distribution is uniform, the same for every
  \(a\). Pairings against \(S+W\) are independent because
  \(S\cap W=0\) and the physical symplectic pairing is nondegenerate.
- Given a syndrome, allowable errors under each \(P_a\) are uniform
  on exactly \(L/2^r\) logical classes. Pairings against \(W\) descend
  through the quotient by \(S\), and vary surjectively along the
  logical space by its nondegenerate pairing. All the classes
  have the same size. Thus the optimal known-law entanglement
  fidelity is \(2^r/L\), and the unknown-law minimax fidelity
  over the family is exactly \(1/L\).

For the last assertion, averaging the \(2^r\) laws gives the fully
uniform physical Pauli law. Given any syndrome of this average,
the logical Pauli law is uniform over \(L\) possibilities, so no
recovery can have entanglement fidelity above \(1/L\). Conversely
uniform random logical correction attains that fidelity for every
member. This is valid even for general CPTP recoveries. For each
syndrome, apply a known reference Pauli to identify the post-syndrome
space with the logical Hilbert space. For any logical recovery
with Kraus operators \(A_j\), its success quantities against the
logical Pauli errors \(P_\ell\) are
\(d^{-2}\sum_j|\operatorname{tr}(A_jP_\ell)|^2\), where \(d=2^K\).
These sum to one over \(\ell\) by Pauli orthogonality and
\(\sum_j A_j^\dagger A_j=I\). Consequently the best fidelity
against a classical mixture of those logical errors is its
largest class mass, and a Pauli correction attains it.

A complementary necessary bound does not assume affine noise.
A stochastic Pauli law that is perfectly correctable has at most
one logical class per syndrome by the
[Knill–Laflamme criterion](https://arxiv.org/abs/quant-ph/9604034).
Its support thus has at most \(N|S|=4^{n-K}\) errors. Uniform
calibration on \(m\) sites requires at least \(4^m\) errors.
Hence \(m\le n-K\). In particular perfect per-law correction
under all proper uniform marginals is only possible for at most
one logical qubit, and the example realizes that limit.

## 2. Explicit codes

For the [five-qubit perfect code](https://arxiv.org/abs/quant-ph/9602019),
use the standard generators
\[
  XZZXI,\quad IXZZX,\quad XIXZZ,\quad ZXIXZ.
\]
Use \(W\) spanned by \(XXXXX\) and \(ZZZZZ\). Each commutes with
the generators; the two anticommute, so their independent logical
classes span the full logical Pauli space. All three nonzero
words of \(W\) have weight five. Thus \(r=2\), \(K=1\), \(m=4\);
each \(P_a\) is perfectly correctable and the unknown-law minimax
infidelity is \(3/4\).

At concatenation depth \(t\), the standard recursively represented
logical \(X,Z\) are still the all-\(X\) and all-\(Z\) strings
on \(n=5^t\) sites. They anticommute because \(n\) is odd. Thus the
same construction matches every proper marginal, now on \(n-1\)
sites. The code distance is at least \(3^t\): a nontrivial outer
logical Pauli requires at least three nontrivial inner blocks,
each subject to the inner distance. Taking \(K\) disjoint equal
blocks raises the logical count: \(W\) is the direct sum of their
two parity spaces, every nonzero word has support at least the
block length, and for \(m\) less than that length there are \(4^K\)
perfectly correctable indistinguishable laws. The common minimax
infidelity is \(1-4^{-K}\).

## 3. Small observed physical error rate with a known common correlated law

Assume \(r=2K\) and \(N\ge L\), as in the five-qubit and concatenated
examples. Replace each \(P_a\) by
\[
 Q_a=(1-\epsilon)\delta_I+\epsilon P_a,\qquad 0\le\epsilon\le1 .
\]
All laws still agree on every calibrated marginal and the full
syndrome. The common marginals are those of
identity mixed with uniform Pauli noise, not those of an iid
low-rate channel. Each single-qubit nonidentity probability is
\(3\epsilon/4\).

A law-aware decoder has worst-over-\(a\) risk
\(\min(1-\epsilon,\epsilon/N)\): the only possible conflict is
at the zero syndrome between the added identity and the
\(P_a\) logical label, and the decoder chooses the more likely.
In contrast, the universal minimax risk is exactly
\(\epsilon(1-1/L)\). The uniform mixture over \(a\) is
identity plus fully uniform physical Pauli noise, whose optimal
Bayes risk is \(\epsilon(1-1/L)\). To attain this lower bound
against every \(Q_a\), correct with the identity class at zero
syndrome. At every nonzero syndrome, choose the correction for
label zero with probability \((N-L)/(L(N-1))\), and that for each
other label with probability \(N/(L(N-1))\). Here labels are the
affine coordinates \(a\) of the syndrome classes, with identity
at syndrome zero labelled zero. The success probability under
each pure \(P_a\) is exactly \(1/L\); under the added identity it
is one. The formula defines probabilities because \(N\ge L\).

At \(\epsilon=1/100\) on the five-qubit code, the observed single-site
Pauli error probability is \(0.75\%\). The common minimax logical
risk is also \(0.75\%\), but with the law known the worst logical
risk is only \(0.0625\%\). On one depth-two block, the former is
unchanged while the latter is at most \(0.01/2^{24}\). This
illustrates an information gap under explicitly correlated
calibration, not a fault-tolerance threshold claim.

## Replay and relation to prior work

Run `node pauli-affine.mjs`. Exhaustive integer checks enumerate all 1,024
physical Pauli strings for the five-qubit code, verify all 20
four-site marginal tables and 64 joint syndrome/logical bins,
and verify the explicit mixed-channel strategy and matching
mixture bound over 2,142 rational cases.

The subspace/marginal step is the usual Fourier form of the
orthogonal-array construction. [Wagner et al.](https://quantum-journal.org/papers/q-2022-09-19-809/)
and their [logical-noise paper](https://arxiv.org/abs/2209.09267)
treat identifiability under structural hypotheses on noise.
The examples here have unrestricted high-order correlation and
do not contradict those sufficient conditions. No claim of
priority, Lean verification, or physical device performance.
