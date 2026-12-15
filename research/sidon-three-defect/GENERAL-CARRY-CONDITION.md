# General carry condition — verdict (Sidon #30, triple program)

**Status:** RESEARCH NOTE + replayable census/LP (not a theorem, not a #30 bound).
**Date:** Dec 10, 2026. **Branch:** `research/general-carry-condition`
(off `origin/research/sidon-three-defect-stability` @ `8d7fc7d`).
**Spec:** `~/workspace/sidon-triple-test/CARRY-GENERAL-CONDITION.md`.
**Scripts:** `general-carry-census.py`, `gcc1-lp.py`,
`carry-degree-concentration.py`, `carry-degree-profile.py` (logs alongside).
No Lean builds (machine contended); Python/spec only. No flagged content touched.

## 0. Headline verdict

1. **Literal GCC-1 is YES — the carry route at the coupling level is dead.**
   The doubling map $Y=\{2X\}$ is a coupling of two uniforms whose
   difference density is exactly $g = 1_{(0,1/2)}$ on $(0,1)$, i.e.
   $C=\int_0^1 g(1-g)=0$. Finite-grid exact check: for odd $n$,
   $\phi(i)=2i\bmod n$ is a complete mapping of $\mathbb Z_n$ (verified
   $n=5,\dots,31$), so the positive differences are exactly one per slot
   of $(0,\tfrac12)$ and none in $(\tfrac12,1)$.
2. **But the literal question was the wrong question.** The doubling map
   fails the pair law (its pair density on $(1,2)$ is
   $[1,1,\tfrac43,\tfrac43,\tfrac23,\tfrac23,1,1]$-shaped; its positive
   mean is $1/8$, not $1/6$), and — decisively — its **actual** overlap
   is $1/12$, not $0$: $C$ is only the independent-like functional, and
   $g$ and $g_2$ are strongly correlated through the same underlying $x$.
   The carry functional $C$ does **not** equal the actual overlap in
   general (the cubic model below is a second witness: $C=1/6$ but actual
   overlap $0.042$).
3. **Refined GCC-1′ (indicator $g$ + pair law on $(0,1)$ and $(1,2)$) is
   NOT obstructed at the triple-law level, nor at the next window
   $(2,3)$.** Finite-grid LP (HiGHS, exact) is feasible at $n=7$ (two
   different $E$) and $n=13$ for the triple law, and feasible at $n=7$
   for the 4-law with the $(2,3)$ window imposed. So the carry route is
   not killed at the $k\le 3$ window level either. Any obstruction must
   live at $k\ge 4$ windows or in Sidon distinctness itself (which the LP
   never imposes). **No general carry theorem, no #30 bound.**
4. **Degree concentration (sub-target) is real and structured.** For the
   quadratic model the max incident-collision load satisfies
   $\max/K = 2.00, 1.75, 1.44, 1.34, 1.25, 1.17$ at
   $K=4,8,16,32,64,128$, so the deletion floor via total/max rises
   $0.084p \to 0.140p$ (vs the $1/12$ worst-case floor). The load is
   essentially a deterministic function of cell position:
   $\mathrm{corr}(\mathrm{load},|f/p-\tfrac12|)\approx 0.80$, mean
   load$/K$ from $0.50$ (cell centre) to $0.94$ (cell edge). Candidate
   limit: $\max/K\to 1$, floor $\to p/6$ — **conjectural**, proof gap
   stated in §4.

## 1. Finite carry census

Setup: one mark per cell, $a_i=i+f(i)$, $f(i)\in[0,1)$, $m$ marks.
$D_k=\{a_{i+k}-a_i\}$. Overlap per adjacent pair $(k,k+1)$ is
$|D_k\cap D_{k+1}|/m$. **Scaling correction (found the hard way):** the
overlap is only meaningful at $m\approx G$ (grid points per cell, as in
the quadratic model where $m=p=$ grid). With $m\gg G$ the distance sets
saturate and the overlap measures coverage, not carry; the first census
run made exactly this error and was discarded. All numbers below are at
$m=G$ (or $m=p$ for the modular models).

| model | $C_{\text{hat}}$ | pair law $(1,2)$ | actual overlap $k{=}1$ | $k{=}2,3,4$ |
|---|---|---|---|---|
| iid uniform | 0.169 | ✓ (≈1.00/bin) | **0.104** | 0.105, 0.107, 0.102 |
| random permutation offsets | 0.171 | ✓ | 0.106 | 0.106, 0.101, 0.103 |
| quadratic $i^2\bmod p$, $p{=}100003$ | 0.168 | ✓ (exact) | **0.1663 (16,628 — reproduces 665088a)** | 0.166, 0.167, 0.167 |
| cubic $i^3\bmod p$, $p{=}100003$ | 0.167 | ✓ | **0.042** | 0.041, 0.042, 0.041 |
| doubling $\{2x\}$ (full orbit mod 20029) | −0.000 | ✗ (4/3, 2/3 middle) | **0.0833 (=1/12)** | 0.131, 0.150, 0.158 |
| sawtooth $\{i\varphi\}$ | — (atomic) | ✗ (atoms) | 0.000 (only 4 distinct distances/col.) | 0 |
| greedy cell-regular Sidon | — | n/a (stalls) | 0 (by construction) | 0 |

Notes:

- **iid/permutation, 0.104 vs $C=1/6$:** the gap is within-column
  multiplicity, computed exactly: with $m=G$ each distance slot gets
  Poisson$(\lambda)$ pairs, so the set overlap is
  $\int_0^1(1-e^{-(1-u)})(1-e^{-u})\,du = 3/e-1 = 0.1036$, matching
  0.1037 measured. $C$ counts pairs; the overlap counts *distinct*
  distances. The quadratic model has owner uniqueness (each distance
  once per column), which is why its actual overlap equals $C$ exactly.
- **Cubic, 0.042:** $i\mapsto 3i^2+3i+1\bmod p$ is 2-to-1, so each
  column has only $\approx p/2$ distinct distances from $p$ pairs;
  set overlap collapses $4\times$ below $C$ although the pair law and
  $C$ are identical to the quadratic case. Second witness that $C\neq$
  actual overlap. (The cubic is already dead as a Sidon candidate from
  within-column repeats; the carry overlap is secondary there.)
- **Doubling, $k{=}1$ overlap exactly $1/12$:** $D_1$ covers $(1,3/2)$
  fully, $D_2$ covers $(5/4,3/2)$ at density $1/3$, so the overlap is
  $\tfrac14\cdot\tfrac13=1/12$ — the density argument, confirmed
  exactly (1669/20028). Overlap *rises* with $k$ (0.131, 0.150, 0.158):
  higher iterates mix, owners become near-unique, actual overlap tends
  toward the pair-count value. $C=0$ at $k=1$ buys nothing.
- **Sawtooth:** overlap $0$ is vacuous — the gaps take only 2 values,
  so it fails Sidon (repeated gaps) and the pair law (atomic pair
  density) separately. $C_{\text{hat}}$ is meaningless for atomic $g$
  (it comes out negative); it is only reported for absolutely
  continuous models.
- **Greedy cell-regular Sidon stalls at cell 838** (grid $G=20000$):
  after 838 marks the difference set ($\approx 838^2/2$ values) is too
  dense for any of the 20000 candidate offsets to place a 839th mark
  without repeating a difference. Overlap $0$ is by construction, but
  the construction cannot reach anywhere near saturation greedily.
- **Answer to census question:** no model achieves overlap $\approx0$
  while keeping the pair law. The only overlap-$0$ models (sawtooth,
  greedy) fail the pair law / saturation outright.

## 2. GCC-1: literal answer YES (doubling map kills it)

$X\sim\mathrm{Uniform}[0,1]$, $Y=\{2X\}$. Then $Y$ is uniform,
$\delta=Y-X$ has density $1$ on $(-\tfrac12,\tfrac12)$ and $0$ elsewhere,
so on $(0,1)$, $g=1_{(0,1/2)}$, $|E|=1/2$, $C=0$. As a stationary
process $f(i+1)=\{2f(i)\}$ this is a genuine offset process with uniform
marginals. Finite-grid version: $\phi(i)=2i\bmod n$ ($n$ odd) has
differences $\phi(i)-i$ running through every residue mod $n$ exactly
once (complete mapping; verified $n=5,\dots,31$ in `gcc1-lp.py`).
This is the explicit coupling the spec asked for — and it kills the
carry route **at the coupling level**: $g$ *can* be $\{0,1\}$-valued.

## 3. GCC-1′ and GCC-2: what the pair law actually forces

The spec's equivalence ("$g$ indicator $\iff$ offset sequence with
difference density $1_E$") is **false as stated** — the doubling map is
a counterexample. The pair law imposes two further conditions the
literal question omits:

**(a) The negative part of $g$ is forced triangular by the pair law
alone.** On $(0,1)$ only $k=1$ pairs can contribute (a $k\ge2$ pair has
difference $>k-1\ge1$), and the pair law density there is $\min(s,1)=s$.
Hence $g(u)=1+u$ for a.e. $u\in(-1,0)$. This is new relative to the
spec (which says the pair law constrains only the sum over $k$ — true
on $(1,2)$, false on $(0,1)$). Census confirms it: iid/quadratic
negative-part error vs triangular is $0.02$/$0.00$; doubling's is $0.45$
— it violates the pair law exactly here.

**(b) Mean pin.** $E[\delta]=0$ plus (a) gives
$\int_0^1 u\,g(u)\,du = 1/6$. For $g=1_E$ this pins
$\int_E u\,du=1/6$ (feasible: $E=(0,\tfrac12)$ gives $1/8$ — this is
exactly why doubling fails; admissible $E$ must reach further right,
e.g. $E=\{1,2,5\}/7$ on the $n=7$ grid, sum $8=7^2/6$ up to rounding).

**GCC-1′ (refined):** is there a stationary triple law with uniform
marginals, $g_+=1_E$, $g_-=$ triangular, and $g_2(u-1)=1-g(u)$ (pair law
on $(1,2)$)? Finite-grid LP (HiGHS, `gcc1-lp.py`):

| test | result |
|---|---|
| triple law, $n=7$, $E=\{1,2,5\}$ | **feasible** (histograms re-verified from solution) |
| triple law, $n=7$, $E=\{1,3,4\}$ | **feasible** |
| triple law, $n=13$, $E=\{1,2,3,4,8,10\}$ | **feasible** |
| 4-law + window $(2,3)$, $n=7$, $E=\{1,2,5\}$ | **feasible** |
| 4-law + window $(2,3)$, $n=7$, $E=\{1,3,4\}$ | **feasible** |

(The $n=7,13$ grids are exactly mean-balanced: positive and negative
means both $8/49$ resp. $28/169$; the atom $P(\delta_2=0)$ is $0.145$ at
$n=7$, $0.084$ at $n=13$, shrinking like $1/n$ as a finite-size effect.)

**GCC-2 verdict — what is forced, what is bottled:**

- Forced by pair law alone: $g_-(u)=1+u$ on $(-1,0)$; hence
  $\int_0^1 u g = 1/6$; hence on $(1,2)$ the sum $g+g_2=1$. No
  equidistribution step is needed for these — they are counting, not
  dynamics.
- **Not** forced by the pair law alone: $g_+$ (the positive half), and
  the split of the $(1,2)$ sum between $g$ and $g_2$. Those need the
  triple law, i.e. the joint law of $(f(i),f(i+1),f(i+2))$.
- Bottled missing step: the LP shows the $k\le3$ windows do not
  obstruct indicator-$g$. The remaining possible obstructions are
  (i) windows $(k,k+1)$ for $k\ge4$ (each couples $g_k^+$ to
  $g_{k+1}^-$; an infinite hierarchy of LP feasibility problems), and
  (ii) Sidon distinctness itself — the LP's triple/4-laws allow
  repeated interval sums, so LP feasibility is necessary, not
  sufficient, for a near-saturating Sidon set. Closing either would
  need a new idea (a $k$-uniform obstruction, or a distinctness-aware
  counting argument); neither is in hand. The honest status is:
  **GCC is open, and the evidence leans against a cheap obstruction —
  the first three windows all say YES.**

## 4. Degree concentration (sub-target from 8d7fc7d)

Quadratic model, loads = incident counted collisions per mark, summed
over adjacent pairs $1\le k\le K$ (exact replay of
`multiscale-carry-replay.py` counting, plus the load tally):

| $p$ | $K$ | total$/p$ | mean load | max load | max$/K$ | implied floor total/max |
|---|---|---|---|---|---|---|
| 10007 | 4 | 0.669 | 2.68 | 8 | 2.00 | 0.084$p$ |
| 10007 | 8 | 1.331 | 5.32 | 14 | 1.75 | 0.095$p$ |
| 10007 | 16 | 2.649 | 10.59 | 23 | 1.44 | 0.115$p$ |
| 10007 | 32 | 5.268 | 21.07 | 43 | 1.34 | 0.123$p$ |
| 10007 | 64 | 10.510 | 42.04 | 80 | 1.25 | 0.131$p$ |
| 10007 | 128 | 20.944 | 83.77 | 150 | 1.17 | 0.140$p$ |
| 100003 | 8 | 1.335 | 5.34 | 14 | 1.75 | 0.095$p$ |
| 100003 | 16 | 2.669 | 10.68 | 24 | 1.50 | 0.111$p$ |
| 100003 | 32 | 5.332 | 21.33 | 44 | 1.38 | 0.121$p$ |
| 100003 | 64 | 10.659 | 42.63 | 81 | 1.27 | 0.132$p$ |

Mean load is $2K/3$ to two decimals throughout. Max$/K$ falls
steadily; the floor (total/max, valid because each deleted mark
addresses at most its load and every counted collision needs an
incident deletion) rises $0.084p\to0.140p$, already beating $1/12$
at $K\ge8$. The max is the same at $p=10007$ and $p=100003$ for fixed
$K$ (14 at $K=8$), so the max is structural, not a $p$-extreme.

**Mechanism (new):** load is driven by cell position.
$\mathrm{corr}(\mathrm{load},|f/p-\tfrac12|)=0.80$ ($p=10007$),
$0.82$ ($p=100003$), $K=64$. Mean load$/K$ by edge-distance decile
(identical at both $p$): $0.50, 0.51, 0.53, 0.55, 0.59, 0.65, 0.71,
0.78, 0.85, 0.91$–$0.94$ from centre to edge. Edge marks are
carry-prone at nearly every scale; centre marks at about half the
scales. Loads are strongly overdispersed vs Binomial$(2(K+1),1/3)$
(max 150 at $K=128$ vs $\approx$116 simulated) because a mark's
collision events across scales share its offset — the Binomial
heuristic is the wrong null. **Candidate limit:** if
$\max/K\to1$ (edge load $\to K$), the floor tends to
$(K/6)/K = p/6\approx0.167p$. This is conjectural: it needs the
per-scale collision probability conditional on $f(i)$ (a conditioned
version of the 8d7fc7d Fourier computation) plus uniformity as
$K\to\infty$ sublinearly in $p$. Not proved here; the empirical trend
is the contribution.

## 5. What is NOT claimed

- No #30 bound and no general carry theorem. The quadratic deletion
  floors ($1/12$ worst-case, up to $\approx0.14p$ empirically) are
  construction-specific.
- Literal GCC-1 YES does not mean a near-saturating Sidon set with
  $C=0$ exists: the doubling witness fails the pair law and has actual
  overlap $1/12$ at $k=1$.
- LP feasibility at $n=7,13$ does not mean a continuum indicator-$g$
  process exists, let alone a Sidon one: it is a finite-grid,
  distinctness-free, $k\le3$-window statement.
- The $p/6$ degree-concentration limit is a conjecture from a trend,
  not a theorem.

## 6. Replay

```
python3 general-carry-census.py        # ~80 s, log: general-carry-census.log
python3 gcc1-lp.py                     # ~1 s,   log: gcc1-lp.log
python3 carry-degree-concentration.py  # ~2 s,   log: carry-degree-concentration.log
python3 carry-degree-profile.py        # ~9 s,   log: carry-degree-profile.log
```
Quadratic control reproduces $p=100003\to16{,}628$ (665088a) and the
multiscale counts are consistent with the 8d7fc7d range
$[16621,16797]$. Next steps if Sven wants them: (i) push the 4-law LP
to $n=9,11$ and add the $(3,4)$ window (5-law); (ii) conditioned
Fourier computation for load given $f(i)$ (toward the $p/6$ floor);
(iii) a distinctness-aware search: can a finite Sidon set realize an
indicator-like $g_+$ on a grid at all?
