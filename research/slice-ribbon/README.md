# Slice–Ribbon: parallel knot fixtures

- **GST Figure 2 (48 crossings):** band-sum of the dotted arc on the n=3, k=1 link (Fig. 1, [Gompf–Scharlemann–Thompson, §8](https://msp.org/gt/2010/14-4/gt-v14-n4-p13-p.pdf#page=30)). The components bound disjoint core disks in the dual handlebody, identified with standard B4; the oriented band supplies the knot's slice disk. The [Epoch AI benchmark](https://epoch.ai/frontiermath/open-problems/slice-ribbon#prompt) supplies the exact PD input and certificate format (CC BY 4.0). This knot is not the two-component surgery link. The [Diao–Pan–Yan stable equivalence](https://arxiv.org/html/2604.17737v1#S1) is not an unlink certificate.
- **18nh_00000601 (18 crossings):** [Oliveira-Smith](https://arxiv.org/html/2603.23717v1#S3) proves smooth sliceness in standard B4 and a fibered handle-ribbon disk. Ordinary ribbonness is a separate question. The PD is from the [Dunfield–Gong archive](https://doi.org/10.7910/DVN/YBDTBT).

```sh
python3 research/slice-ribbon/enumerate_cores.py
```

The fixed-diagram pilot counts reversal-deduplicated simple paths in the subdivided planar dual for 2–8 arc encounters, assigning over/under choices at each interior encounter. It yields 69,743 paths (3,148,732 decorated cores) for the 18-crossing input and 275,310 paths (13,712,017 decorated cores) for GST. These are not counts of distinct admissible oriented bands up to isotopy. No twist choices, band surgeries, or unlink tests were run.

**Next test:** replay Dunfield–Gong's [one-band positive control](https://arxiv.org/pdf/2512.21825#page=15), then implement oriented surgery on the enumerated bands. A positive result must retain an exact Reidemeister/band sequence to a crossingless unlink with one more component than the number of bands. A bounded miss is not evidence of non-ribbonness. Ordinary knot Khovanov homology is not a framed-link handle-slide invariant; a trace invariant would need an actual comparison theorem and specified boundary data.
