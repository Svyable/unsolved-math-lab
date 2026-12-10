# Near-full density and short-difference coverage do not force proximity to a perfect core

## Statement

There are matched ambient circumferences v=m²−m+1 admitting perfect cores, and linear Sidon sets B in [0,v−1] of size n=m−d with d=o(m), such that:

* For any prescribed prefix h=o(m^{3/2}), B can be chosen to miss only o(m) of the positive differences through h.
* For **every** perfect cyclic core D of size m in the ambient v, and every injection matching B to distinct original marks of D, the total circular travel is at least (1/4−o(1))m d². One can arrange d≥(m−1)^{3/4}, so this is ω(m²).

The conclusion allows arbitrary deletion of the d unmatched original marks and comparison to any perfect core, including any rotation or multiplier. It falsifies a bridge based only on density 1−o(1) and short coverage. It does **not** treat the much stronger critical size window n=m+O(√m) or a forced saturated endpoint profile.

## Construction and coverage

Choose q→∞ through primes and let q' be the largest prime at most q−q^{3/4}. The [prime number theorem](https://dlmf.nist.gov/27.12) implies q'/q→1: every fixed positive relative-length interval immediately below a fixed fraction of q contains a prime for large q. Set m=q+1, n=q'+1 and d=m−n. By [Singer's construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4), both v=m²−m+1 and v'=n²−n+1 admit perfect cyclic cores. Read a translated smaller core as ordinary integers in [0,v'−1] and then embed that integer set in [0,v−1]. Its integer Sidon property is unchanged.

For any d₀≤h≤(v'−1)/2, among the v' circular translations of the smaller core, the unique residue-d₀ pair fails to read as a positive difference d₀ in exactly d₀ readouts. Thus some readout misses at most h(h+1)/(2v') differences through h. For h=o(m^{3/2}) this is o(m), and the same choice works throughout the prefix. No statement about new modular differences in modulus v is needed.

## Uniform obstruction to partial transport

The empty ambient arc has length g=v−v'=d(m+n−1)=(2+o(1))md. For any perfect core of size m, its count in every cyclic interval J differs from m|J|/v by O(√m log m), uniformly in all perfect sets. Indeed the nontrivial Fourier coefficients of its indicator have modulus √(m−1), from the difference identities. The absolute Fourier sum of an interval is O(v log v) by the geometric progression bound |hat(1_J)(j)|≤min(|J|,v/(2 min(j,v−j))). Fourier inversion yields the discrepancy.

After discarding the d unmatched source points, the original points more than t from [0,v'−1] number at least

    ( (m/v)(g−2t) − O(√m log m) − d )_+

for 0≤2t≤g. All retained points counted in this expression must travel more than t, since their targets lie in [0,v'−1]. Sum over nonnegative integer t (layer cake). At t/(md)=r, the displayed lower bound divided by d converges uniformly on 0≤r≤1/2 to (1−2r)_+, using d≫√m log m and g∼2md. Normalizing the sum by md² therefore gives at least ∫₀^{1/2}(1−2r)dr=1/4. This proof is uniform in the reference core and in the injection.

## Replay and next proof gate

Run `node research/sidon-three-defect/rank-deficit-transport.mjs`. Exact checks: 4,606 smaller-core translations, 9,744 reference cut/size pairs, 2,277,349 deep-gap interval counts, and 3,824 positive partial-transport lower bounds. The script verifies finite identities and uses measured interval discrepancy; the uniform discrepancy bound and asymptotic prime choice are written proofs, not Lean-certified.

The earlier mark-transport obstruction is unchanged. Any attempt to turn it into a saturation contradiction now needs the correct second-order size or another profile hypothesis, not merely density 1−o(1). The next falsification test is to keep n=m+O(√m) and try to create a large localized mass imbalance while retaining near-complete short coverage. No improved Erdős #30 bound or priority claim.
