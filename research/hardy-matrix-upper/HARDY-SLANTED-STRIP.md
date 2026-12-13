# Connected exclusion strip for the Hardy stationary moment tape

**Status:** computer-assisted exclusion for an explicit truncated moment problem.
Not a Lean proof, a new global optimum, or a proof of Kovalev's full conjecture.

## Statement and scope

Take the rational tape defined by `jets` in [the replay](slanted-strip.mjs):
its first result is the sequence H (the zero-order component of each jet).
For every parameter pair

    a = 1.58 + t, B = 1.89 - t + u,
    -0.0015 ≤ t ≤ 0.012, |u| ≤ 0.00008,

there is no positive measure on [0,1] with H as its initial moment sequence.
In particular, **if** a strict stationary two-atom-plus-dust candidate
requires that positive-measure representation of the hidden gamma share,
it cannot occur in this strip. The certificate tests the moment necessity;
it does not independently derive that reduction from the original optimization.

This is the branch arising in the study of §6 of
[Kovalev, Hardy-type norms of matrices](https://arxiv.org/abs/2607.17373v1).
The preceding model work is in [the two-atom study](TWO-ATOMS-THEOREM.md).
The previous exclusion on the same slanted coordinates covered
0.002 ≤ t ≤ 0.005 with the same u-range. The new continuous strip has
4.5 times its area and contains it.

## Certificate

If H is a moment sequence of a positive measure on [0,1], then for every
polynomial p and j,w in {0,1}, the integral of x^j (1-x)^w p(x)^2 is
nonnegative. The replay evaluates its linear expression in the H moments.
It checks 270 closed t-intervals of width 0.00005, each paired with the
full closed u-interval. Each box uses one of 28 frozen integer polynomials.
The cover has no seams: neighboring boxes share their closed boundaries.

The verifier encloses the value and first derivatives at each box center
and the three second-order Taylor coefficients on the whole box. For box
radii r,s, the upper bound adds the absolute first-order terms and
r² times the supremum of half the pure t derivative of order two,
rs times the supremum of the mixed derivative, and s² times the
supremum of half the pure u derivative of order two, all taken in absolute
value. All arithmetic is outward-rounded BigInt dyadic interval arithmetic,
including interval endpoints and center radii. Any zero-containing denominator
causes the replay to fail rather than assume regularity. Numeric witness
selection is not trusted for any sign bound.

## Replay

From the repo root:

```bash
node research/hardy-matrix-upper/slanted-strip.mjs 256
node research/hardy-matrix-upper/slanted-strip.mjs 384
```

Both precisions accepted 270/270 boxes and all 28 witnesses, with a strict
upper bound below −12,786,087,000 in the displayed integer witness scaling.
This is a sign certificate, not a normalized objective margin.

The next mathematical question is whether one can generate a sign-stable
family of witnesses, so crossing a region no longer requires a precomputed
list of integer polynomials.
