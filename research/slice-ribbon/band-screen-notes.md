# Actual band surgery: bounded replay

The projected-core census in this directory is separate. This second
experiment runs Spherogram's oriented band surgery on the exact PD fixtures.
For 18nh_00000601, [Oliveira-Smith](https://arxiv.org/abs/2603.23717)
proves smooth sliceness; failing to find a ribbon certificate is not a result
about non-ribbonness. GST Figure 2 remains a distinct fixture.

Replay from this directory with Python 3.12:

    python -m pip install snappy==3.3.2 spherogram==2.4.1 networkx==3.7
    python band_screen.py 18nh_00000601.json --encounters 4 | diff -u expected-18-simple.json -
    python band_screen.py 18nh_00000601.json --paths shortest --encounters 4 --second-budget 10 | diff -u expected-18-shortest.json -
    python band_screen.py gst-figure2.json --paths shortest --encounters 4 --second-budget 10 | diff -u expected-gst-shortest.json -

The first replay considers the Spherogram simple-path generator with ≤4
interior encounters and ≤2 half-twists. Counts are generator outputs,
not isotopy classes or a claim to exhaust all projected cores. In
particular the multigraph generator may repeat specifications. The
shortest-path replay uses the corresponding restricted Spherogram generator
and is a separate run, not disjoint evidence.

The one-band screen rejects nonzero linking or a Fox coloring dimension
different from 2 over one of F₃,F₅,F₇,F₁₁,F₁₃. Fox nullity is computed by exact
elimination; crossingless components contribute one free parameter apiece.
The two-band follow-up selects up to the specified budget of distinct reduced PDs ordered by
crossing count and band specification, from zero-linking first outputs.
It tries a second shortest-path split with ≤2 encounters and ≤2 half-twists.
One-band Fox rejections are not pruned from this follow-up. Nonzero first
linking can be pruned: splitting one component by an oriented band in the
complement of the other preserves the sum of its linking numbers with that
other component.

Only a diagram reduced to the correct number of crossingless circles by
`basic` simplification is counted as an unlink. Failure to simplify, even
when all Fox tests agree with the unlink, is inconclusive. The script
separately checks a literature-style known ribbon control: K6a3 with band
`1201_0_1` and global simplification. That control actually needs more than
`basic`, illustrating the false-negative risk. It also checks the Fox
calculation against the trefoil and the crossingless unlink.

**Next expansion.** For k bands remaining, each Fox dimension can change by
at most k over an odd prime field. Indeed the double branched covers of
successive links are Dehn fillings of the same manifold along the lifted
band, so both first homology dimensions come from imposing at most one
linear relation on a common vector space. Fox nullity is one plus first
homology dimension of the double branched cover. This gives an exact
multi-band filter to add before investing in stronger unlink recognition;
it was not used to prune this run.

## Seeded global follow-up

The 61 shortest-path, zero-linking, Fox-compatible first outputs for 18nh_00000601 also received global simplification. None reduced to the unlink; the smallest residual had 17 crossings. Replay:

    PYTHONHASHSEED=0 python global_followup.py 18nh_00000601.json | diff -u expected-18-global.json -

## Results and related proofs

- 18nh_00000601: 128,595 first-stage simple-generator outputs and 26,003 second-stage outputs; no crossingless unlink found. After linking and five Fox screens, 2,143 first outputs were inconclusive.
- GST Figure 2: 39,157 shortest-generator first-stage outputs; 1,141 survived linking and the five Fox screens. The second stage from 10 reduced first outputs evaluated 66,799 second outputs. Neither stage found a crossingless unlink.
- Separate kernel-checked strategy regressions: [1168/1218 block-size boundary](https://github.com/Svyable/erdos-1168/pull/5) and [514(ii)/1115 length conventions](https://github.com/Svyable/erdos-514/pull/25). Neither asserts a new solution to the underlying conjecture.
