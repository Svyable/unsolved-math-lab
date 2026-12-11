# The two renewal endpoints are jointly realizable without the bulk

This is a falsification test for the proposed next step in
[BOUNDARY-RENEWAL-INVERSE.md](BOUNDARY-RENEWAL-INVERSE.md).
Seeing both renewal profiles is not in itself incompatible with
Sidon difference uniqueness: a sparse genuine Sidon set can realize
both simultaneously. This does not give near-extremal Sidon sets.

## A low-digit Sidon placement lemma

Given m requested integer locations x_i anywhere in [1,N], even
with repetitions, choose m distinct integers b_i in a Sidon ruler
of diameter D=O(m²) with all b_i in [0,D]. An elementary ruler is
b_i=2pi+(i² mod p) for i=0,…,m−1, with an odd prime p≥m and p=O(m)
by Bertrand's postulate. Equality of ordered nonzero differences
first forces equality of the index differences (the signed
low-digit discrepancies differ by less than 2p). Reducing the
residual equality modulo p then forces equality of the index sums,
since the common index difference is nonzero modulo p. This forces
the same ordered pair.

Suppose D<N and put Q=2D+1. For every i choose

    t_i=min(floor((x_i−1)/Q), floor((N−1−D)/Q)),
    a_i=1+Qt_i+b_i.

All a_i lie in [1,N], and |a_i−x_i|≤Q+D. If two differences
a_i−a_j and a_k−a_l agree, the difference of their low-digit parts
has absolute value ≤2D. Equality modulo Q forces those low-digit
differences to be equal as integers. If i≠j, the Sidon property
of the low digits implies (i,j)=(k,l). Also distinct i give distinct
a_i. No assumptions about the coarse blocks or their differences
are needed: repeated coarse differences are handled by the low digits.

## Realize both endpoint profiles

Use the scales from the inverse theorem: M=floor(√2 N^(3/4)) and
the near-extremal reference mass w_N=√2 N^(1/4). Let ν=(1/2)dU,
where U is the same uniform renewal function. At each end take
quantile sites for ν restricted to [0,R_N], R_N=N^(1/16): for
1≤j≤floor(w_N ν([0,R_N])), take the first t with U(t)/2≥j/w_N.
The target locations are 1+floor(Mt) on the left and
N−floor(Mt) on the right. The intentional repeated targets at
the left and rightmost sites encode the atoms of ν. Each target
list, with atom weights 1/w_N, converges vaguely to ν in its
own scaled endpoint coordinate, by the cumulative mass formula.

The total list length m is O(w_N R_N)=O(N^(5/16)), using the
linear growth of U. Both lists are inside [1,N] for large N,
and are separated because R_N M=o(N). The placement lemma
perturbs every site by O(m²)=O(N^(5/8))=o(M), preserves every
limit on compact sets, and makes their union an actual Sidon set.
For the vague-limit assertion, counts in any fixed compact and
its unit enlargement are O(w_N) by the quantile construction;
uniform continuity of a compactly supported test function
controls the total normalized perturbation. Points from the
opposite end remain outside every fixed compact.

Thus there really are Sidon sets with the two endpoint renewal
profiles at the reference weight, and even the required
N^(1/4)/√2 points per end in strips of width O(N^(5/8)).
These test sets have only O(N^(5/16)) points, not order √N.
The reference scaling 1/w_N is fixed, not computed from their
smaller cardinality.

## Consequence for the inverse attack

A contradiction cannot come solely from the two limiting boundary
profiles plus difference uniqueness within and between the end
clusters. It must enforce something else: bulk size and occupancy,
joint short-difference saturation, or additional control on the
finer endpoint scale. In particular the placement construction is
not a lower bound on the target coefficient and does not prove
the inverse theorem's necessary conditions are sufficient.

`node low-digit-replay.mjs` checks 400 arbitrary block patterns and
1,931,800 pair differences using exact safe integers. The quantile
and scaling arguments are written; no Lean or priority claim.
