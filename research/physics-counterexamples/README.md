# Physics Counterexample Bench

Keep mathematical countermodels here before widening their interpretation. Record the exact claim, admissible models, a replayable witness, prior work, and what the witness does not establish.

## QN-01: Proper marginals do not certify a global noise bound

**Calibration case, not a novelty claim.** Let n ≥ 2 and 0 ≤ p ≤ 1/2. A stochastic Pauli-X channel applies X on the sites marked by an n-bit random error string E. Suppose every proper marginal of E is jointly independent Bernoulli(p). This does not imply that the probability of flipping every site is at most p^n. Among all such error laws the exact range is [0, p^(n−1)].

**Proof.** Let Q be the product Bernoulli(p) law and P any qualifying law. For every pair of cube vertices differing in one bit, the respective differences P−Q sum to zero by the delete-one marginal condition. The cube is connected, so P(x) = Q(x) + t (−1)^(n−|x|), where t = P(11…1) − p^n. Conversely this perturbation preserves every proper marginal and normalization. For p ≤ 1/2 the product masses decrease with Hamming weight. On the plus class the smallest mass is p^n (at weight n); on the minus class it is p^(n−1)(1−p) (at weight n−1). Thus −p^n ≤ t ≤ p^(n−1)(1−p), and every value in this interval is attained. The endpoint p=0 is the point mass at zero.

Each endpoint defines a physical completely positive trace-preserving channel as a classical mixture of tensor products of Pauli X and identity. At n=4 and p=0.01 the same proper marginals allow either zero full flips or probability 10^−6, as opposed to the product prediction 10^−8. A local-stochastic assumption of rate p bounds the chance that the error support contains S by p^|S| for *all* sets S. The upper endpoint violates precisely the full-set condition, so this is not a contradiction of a fault-tolerance theorem that assumes that condition. An all-site flip is not asserted to be a logical failure of a general code, and this construction makes no empirical noise claim.

**Replay:** `node check.mjs`. Exact BigInt arithmetic checks normalization, nonnegativity, every delete-one marginal, both endpoints, and infeasibility one count beyond each endpoint for n=2–9 and four rates. The symbolic proof proves the general statement; the finite replay is a regression check.

**Prior context:** [Aliferis and Preskill, local stochastic noise](https://arxiv.org/abs/0810.4953) defines the fault-path condition. [Fontana and Semeraro, multivariate Bernoulli laws with specified moments](https://www.sciencedirect.com/science/article/pii/S0047259X18300241) supplies the general prior context for marginal-versus-higher-order bounds.

**Next target:** For a specific repetition-code decoder and matched k-site calibration data, bound the actual decoder failure probability, not just a full flip. Use finite linear programming only to find candidate extremizers; promote a result only with an exact primal and dual certificate or a closed-form proof and prior-art check. No experimental or publication claim.

### QN-03: low-order calibration with fixed full syndrome histogram

[Exact marginal LP and closed pairwise solution](QN-03-MARGINAL-LP.md): odd-order constraints are the only additional constraints, the pairwise model has a clipped minimax decoder, and its fixed-p error exponent is unchanged even though its exact finite risk is larger.

### QN-04: every proper marginal can hide the entire logical Pauli

[Affine logical-noise counterexample](QN-04-AFFINE-LOGICAL.md): four perfectly correctable laws on the five-qubit code match all proper marginals and the complete ideal syndrome distribution yet force 75% common minimax entanglement infidelity. A separate rare correlated-mixture model gives an exact small-error gap.

### QN-05: sharp bounds with iid-depolarizing proper marginals

[Sharp representative and minimax risks](QN-05-IID-CALIBRATION.md): on the five-qubit perfect code, iid-matching calibration leaves an exact p⁴ fixed-decoder ambiguity and an exact p⁵ minimax penalty. The full syndrome histogram is redundant. Run `node pauli-biased.mjs` for the exact finite certificate.

### QN-06: exact minimax decoder transition

[Full usual depolarizing-range minimax](QN-06-MINIMAX-TRANSITION.md): exact saddle-point solution for 0≤p≤3/4. Above p≈0.4313 the optimal universal decoder uses a specific randomized correction whose risk is constant over the entire compatible noise family.

### QN-07: tie-breaking on the Steane code

[Steane seventh-order minimax](QN-07-STEANE-TIES.md): iid-optimal random tie-breaking is exactly minimax at low rates with excess order p⁷, whereas a particular iid-optimal deterministic policy produces order p⁶ excess under the same observed data.

### QN-08: deterministic derandomization of the Steane minimax decoder

[A deterministic rule over GF(8)](QN-08-STEANE-DETERMINISTIC.md) matches the randomized tie rule on every compatible law, so it avoids the bad lexicographic policy without needing randomness.

### QN-09: unavoidable eighth-order penalty on the Shor code

[Explicit 192-cube adversarial law](QN-09-SHOR-UNAVOIDABLE.md): unlike Steane and the five-qubit code, the nine-qubit Shor code has an unavoidable p⁸ penalty even with all proper marginals and the syndrome histogram fixed. An eighth-order excess remains under the known-law optimum.

### QN-10: exact Shor minimax risk at low and moderate rates

[Sharp minimax risk and least-favorable law](QN-10-SHOR-EXACT-MINIMAX.md): on 0≤p≤3/7, the exact excess is 24160(p/3)⁸−6144(p/3)⁹. A 35-orbit packing problem has matching exact primal and dual certificates, and iid-optimal uniform tie-breaking is minimax.

### QN-11: Leading calibration penalty for arbitrary stabilizer codes

[General leading-order LP](QN-11-GENERAL-LEADING-CALIBRATION.md): full-support stabilizer characters remove specific leading tensor cubes, and an exact [[5,1,2]] example changes the order-(n−1) penalty from 12 to zero when the full histogram is fixed.

### QN-12: Exact residual with full calibration

[The fifth-order certificate](QN-12-FIFTH-ORDER-RESIDUAL.md) gives the exact residual minimax excess **512(p/3)^5** for the QN-11 distance-two code, 0≤p≤3/20, even with the full syndrome histogram matched. A compatible least-favorable law reaches the same risk under known-law Bayes recovery.
