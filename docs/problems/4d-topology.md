# 4D topology: Round 001
**Status snapshot: 2026-12-05.** Computational outputs are not proofs of open conjectures. The two OpenAI companion claims noted below are outside the published [Lean comparator scope](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/381.md).

| Target | Disposition | Next test |
|---|---|---|
| Slice–Ribbon | Keep the smooth slice knots GST Figure 2 and 18nh_00000601. Topological sliceness is insufficient. | [Exact fixtures and bounded enumeration](../../research/slice-ribbon/README.md). |
| 11/8 | (20,−16) violates Furuta. (86,−64) is the first numerical gap in [Hopkins–Lin–Shi–Xu](https://www.ams.org/cams/2022-02-02/S2692-3688-2022-00004-3/S2692-3688-2022-00004-3.pdf#page=4), not a known smooth example. | Find or obstruct a geometric tenth ambient surgery in the [degree-six construction](https://arxiv.org/pdf/2109.05089#page=7). |
| LeBrun | Davis ruled out; Lin–Martelli's real-hyperbolic cover not settled. | [128-cell audit](../../research/lebrun-hyperbolic-4/README.md). |
| 2-knot unknotting / Gluck | [OpenAI claims a disproof](https://github.com/openai/math/pull/7) for cyclic-group 2-knots. The 2-twist-spun P(3,5,7) fails the cyclic-group test: its double branched cover has first homology of order 71. | As a separate Gluck problem, use [Miyazawa's one-roll P(−2,3,7) cover](https://arxiv.org/html/2507.03798v1) with standard twist-roll controls. |
| Smooth Schoenflies | Puncturing and recapping an exotic sphere cannot put it in standard S4; an actual exotic side in standard S4 would require an exotic complement. | [Gabai–Naylor–Schwartz](https://web.math.princeton.edu/facultypapers/Gabai/Doubles.Gluck.pdf) provides ambient embedding controls for punctured Gluck twists of ribbon doubles. Digitize a specified mixed disk pair before classifying it. |
| Kirby 4.18 | Standard Akbulut–Kirby sphere cannot be a counterexample. [OpenAI claims](https://github.com/openai/math/pull/7) its knot-bar examples require both 1- and 3-handles; no independent review established here. | Audit the companion puncture obstruction separately. Do not confuse an obstruction to all decompositions with failure to simplify a particular diagram. |

## Second intake: priorities and vetoes
- **Lead with GST**: the Fig. 2 knot, L_{3,1} and versions of Property 2R are distinct objects/statements. The ribbon search has a clear positive certificate.
- **Degree 7 is a negative control, not a live symplectic isotopy target.** [Siebert–Tian Theorem C](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n2-p09.pdf) covers degrees through 17, and the [2026 problem list](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=273) starts the open range at 18. Smooth rim surgery alone does not certify a symplectic embedding in standard CP2. Some smooth inequivalent curves even retain cyclic complement groups ([Finashin](https://arxiv.org/abs/math/0011227)). The group test needs an independent symplectic construction.
- The simply connected smooth circle-action proposal is already covered by [Fintushel's classification and Perelman's theorem](https://arxiv.org/pdf/1407.0840#page=5). Kirby's proposed general cousin is the same universal question; a restricted K3 version needs its own statement. Ordinary cork boundaries are generally homology spheres, not specified copies of S3.
- The remaining suggested additions need separate screening before entering the ranked queue. In particular, a conjecture status is not inherited from a proposed construction.

[Research dossier template](../../research/_template/README.md)
