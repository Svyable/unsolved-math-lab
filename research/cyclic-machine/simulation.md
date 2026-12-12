# Cyclic-machine particle theory — simulation

**Code:** `simulate.py` · **Outputs:** `results.json`, `results.txt` ·
**Seed:** 20261211 (numpy PCG64; rerunning reproduces `results.json`
byte-identically, verified) · **Runtime:** ~13 s

## Model and methods

A particle is a cyclic instruction list of length $N$ over
R/L/U/D/F/B $= \pm\hat x,\pm\hat y,\pm\hat z$, executed one step of length
$a$ per tick $\tau$, then repeated. Units $a=\tau=1$, so $c=a/\tau=1$.
Net displacement per period is the vector sum $\vec D$; mean velocity
$\vec v=\vec D/N$, $v/c=|\vec D|/N$.

- **Exact:** counting DP over displacement vectors (exact integer counts,
  total $6^N$), verified against brute-force enumeration for $N\le7$.
  Exact results reported up to $N=32$; reachability characterization
  verified against the DP for $N\le20$.
- **Monte Carlo:** 60,000 uniform random lists per $N\in\{4,\dots,256\}$;
  fixed-$\vec D$ ensembles by exact uniform conditional sampling
  (step chosen with probability ∝ exact number of completions to the
  target), 4,000 samples each; plus a "pair construction" ensemble
  (base steps + random cancelling pairs, shuffled) for comparison.
- Direction isotropy is measured by $\langle\sum_i \hat D_i^4\rangle$
  (isotropic value $3/5=0.6$; axis direction $=1$, face diagonal $=1/2$,
  body diagonal $=1/3$) and mean max axis alignment
  $\langle\max_i|\hat D_i|\rangle$ (uniform-sphere reference from
  200,000 samples: 0.8313).

## 1. Ensembles: velocity distribution and isotropy

### Unconditional, fixed $N$

Random lists are random walks: typical speed shrinks like $1/\sqrt N$,
not $O(c)$. RMS speed is exactly $1/\sqrt N$ (each step contributes
$\langle\text{step}\,\text{step}^T\rangle=\tfrac13 I$); mean speed
$\approx0.9213/\sqrt N$ (Maxwell mean, matched to 3 digits at $N=256$).

| $N$ | mean $v/c$ | RMS $v/c$ | SD | $P(v>0.5c)$ | max seen (60k) |
|---|---|---|---|---|---|
| 4 | 0.4598 | 0.4994 | 0.1949 | 0.3536 | 1.0000 |
| 8 | 0.3270 | 0.3538 | 0.1349 | 0.0970 | 0.8839 |
| 16 | 0.2310 | 0.2501 | 0.0961 | 0.00585 | 0.7016 |
| 32 | 0.1633 | 0.1771 | 0.0684 | 0.00003 | 0.5625 |
| 64 | 0.1153 | 0.1250 | 0.0483 | 0 | 0.3664 |
| 128 | 0.0813 | 0.0883 | 0.0344 | 0 | 0.2744 |
| 256 | 0.0576 | 0.0625 | 0.0243 | 0 | 0.1861 |

So a "typical" long list is a slow particle; near-$c$ motion is a
large-deviation event whose probability collapses with $N$
($P(v>0.9c)=0.0044$ at $N=4$, zero in 60,000 samples for $N\ge8$).
Exact $P(\vec D=0)$: 0.0694 ($N=4$), 0.0266 ($N=8$), 0.00984 ($N=16$),
0.00356 ($N=32$); zero is impossible for odd $N$ (parity).

### Isotropy: yes in bulk moments, no exactly

Bulk direction statistics look isotropic, increasingly so with $N$:
exact $\langle\sum\hat D_i^4\rangle = 0.5994$ ($N=8$), $0.6005$
($N=16$), $0.6006$ ($N=32$) vs isotropic $0.6000$; component variances
$\mathrm{Var}(D_i)/N\approx1/3$; mean max axis alignment $0.8310$ at
$N=256$ vs $0.8313$ uniform-sphere. This is the CLT: $\vec D$ is
approximately Gaussian with covariance $(N/3)I$.

But this isotropy is only statistical and only after averaging over
speeds:

- **Fixed-speed shells are strongly anisotropic.** Conditioning on exact
  $|\vec D|$ (exact DP, $N=16$): the $v=0.125c$ shell (probability
  0.0415) is 100% axis-aligned ($\sum\hat D_i^4=1$); the $v=0.2165c$
  shell (0.0267) is pure body-diagonal type ($=1/3$); other shells give
  $0.5$, $0.68$, $0.82$, etc. Almost every shell has axis-aligned
  fraction exactly 0 or 1. The anisotropy does not shrink with $N$ at
  fixed exact shell ($N=32$ shells show the same pattern); it is only
  washed out by binning over a speed range $\gg 1/N$.
- **The speed cap is direction-dependent** (see photon-like below):
  the support of $\vec D$ is the octahedron $|\vec D|_1\le N$ with a
  parity constraint, not a sphere. Preferred axes are exact, not a
  finite-$N$ artifact.

### Fixed net displacement

Fixing $\vec D$ as a vector fixes $\vec v$ trivially; the content is
internal fluctuation. RMS deviation of the running position from the
straight line $0\to\vec D$ (exact conditional ensemble, $N=16$):
1.691 at rest ($\vec D=0$, $v=0$), 1.633 at $\vec D=(4,0,0)$
($v=0.25c$), 1.464 at $\vec D=(8,0,0)$ ($v=0.5c$); mean max deviations
2.65 / 2.57 / 2.30. Pair construction at $N=64$: RMS deviation 3.282
(rest), 3.192 ($0.25c$), 2.162 ($0.75c$), 0 (photon). Internal
excursion scales $\sim0.41\sqrt N$ at rest and shrinks as $v\to c$,
vanishing only for the all-same list.

Ensemble definition matters for composition even when path statistics
agree: at $N=16$, $\vec D=(4,0,0)$, the uniform conditional ensemble
has mean step counts R 5.14, L 1.14, U/D/F/B ≈ 2.43 each, while pair
construction gives R 6.01, L 2.01, transverse ≈ 2.00 each — yet RMS
path deviation is nearly the same (1.633 vs 1.617).

### Photon-like vs mixed

Deterministic lists, $N=24$:

| list | $\vec D$ | $v/c$ | max deviation from straight line |
|---|---|---|---|
| R×24 | (24,0,0) | 1.0000 | 0 |
| (RU)×12 | (12,12,0) | 0.7071 | 0.707 |
| (RUF)×8 | (8,8,8) | 0.5774 | 0.816 |
| (RRRU)×6 | (18,6,0) | 0.7906 | 1.061 |
| R×23+U | (23,1,0) | 0.9592 | 1.355 |
| R×12+U×12 (blocked) | (12,12,0) | 0.7071 | 8.485 |

Maximum mean speed in direction $\hat u$ is $\max_i|\hat u_i|\,c$
(every step should maximize step·$\hat u$): $1.000c$ on axis,
$0.816c$ for $(2,1,1)/\sqrt6$, $0.802c$ for $(3,2,1)/\sqrt{14}$,
$0.707c$ face diagonal, $0.577c$ body diagonal. **Only axis-aligned
motion reaches $c$, at any $N$.** A diagonal "photon" is stuck at
$0.577$–$0.707c$ with a staircase path. Also note order matters beyond
$\vec D$: alternating vs blocked RU lists have identical $\vec v$ but
internal deviations 0.707 vs 8.485.

## 2. Circles, helices, waves

Square loops R$^s$U$^s$L$^s$D$^s$ (closed, $\vec D=0$, $v=0$):
FFT of the transverse complex position peaks exactly at the period
$4s$ ticks; fundamental power fraction 0.971 ($s=2$) rising to 0.984
($s=8$), third harmonic 0.029 → 0.013; circular autocorrelation
$-1$ at half period, $+1$ at one period; RMS radius $\approx0.91s$.
It is a square, not a circle — the harmonics quantify that — but it is
already ~98% fundamental.

Helices R$^s$U$^s$L$^s$D$^s$F$^t$: FFT peak period is exactly
$N=4s+t$ in all 12 cases; fundamental power fraction falls as the
forward dwell $t$ grows (s=4: 0.972 at $t=1$ → 0.824 at $t=8$;
s=1, $t=8$: 0.373) because F steps pause the transverse motion.
Autocorrelation at one period is $+1$ (exact periodicity).

**Wavelength vs momentum fails de Broglie.** With wavelength
$\lambda$ = advance per turn $=t\,a$ and momentum proxy $p=|\vec D|=t$,
$\lambda$ *grows* with $p$: $\lambda p=t^2$ ($t=1,2,4,8$ →
$\lambda p=1,4,16,64$), the opposite of $\lambda=h/p$. Varying loop
size $s$ at fixed $t$ changes $N$ (energy proxy), radius, and
$m$-proxy $N-t$, but leaves $\lambda$ and $p$ unchanged. Travelling
waves R$^k$UR$^k$D behave the same way: $\lambda=2k$, $p=2k$,
$\lambda p=4k^2$, $v/c=2k/(2k+2)\to1$ as $k$ grows with transverse
amplitude stuck at one step. The only exact wave identity is the
tautology $\lambda f=v_z$ with $f=1/(N\tau)$.

Honest caveat: FFT/autocorrelation here confirm *imposed* periodicity.
The model has no dynamics that would select or stabilize these
sequences; any list is exactly periodic by construction.

## 3. Speed quantization

$\vec D$ is reachable in exactly $N$ steps iff $|\vec D|_1\le N$ and
$N-|\vec D|_1$ is even (base steps + cancelling pairs; verified vs DP,
$N\le20$). Hence $v/c=\sqrt{m}/N$ for a finite set of integers $m$.

| $N$ | distinct speeds | distinct directions | smallest nonzero $v/c$ | mean gap | gap near $0.5c$ | largest speed $<c$ |
|---|---|---|---|---|---|---|
| 10 | 32 | 770 | 0.14142 | 0.03226 | ~0.02–0.038 | — |
| 20 | 121 | 4,994 | 0.07071 | 0.00833 | ~0.0050 | 0.95132 |
| 32 | 309 | 19,586 | 0.04419 | 0.00325 | ~0.00195 | — |
| 50 | 772 | 74,114 | 0.02828 | 0.00130 | ~0.0008–0.0016 | 0.98020 |
| 51 | 688 | 88,742 | 0.01961 | 0.00143 | ~0.00077 | 0.98059 |
| 100 | 3,287 | 569,858 | 0.01414 | 0.00030 | 0.00020 | 0.99005 |

- **Low-$v$ spacing:** smallest nonzero speed is $\sqrt2/N$ for even
  $N$ (type $(1,1,0)$; zero is allowed) and $1/N$ for odd $N$ (zero
  forbidden). First speeds at $N=100$: 0, 0.01414, 0.02000, 0.02450,
  0.02828, 0.03162, 0.03464, … — relative spacing is coarse at low $v$
  even when absolute spacing is small.
- **Near $c$:** the gap below $c$ is 0.0487 ($N=20$), 0.0198
  ($N=50$), 0.00995 ($N=100$) — much coarser than mid-range gaps,
  because near-$c$ displacements must be near-axis.
- Distinct speeds grow $\approx0.31$–$0.33\,N^2$; max gap
  $\sqrt2/N\to0$, so speeds become dense in $[0,1]$ as $N\to\infty$
  *across directions*. But at any fixed non-axis direction the cap
  $\max_i|\hat u_i|<1$ persists for all $N$. Versus relativistic
  continuous $v\in[0,c)$ in every direction: finite $N$ gives a
  discrete, parity-constrained, direction-capped set; only the
  $N\to\infty$ speed *magnitudes* approach a continuum.

## 4. $E$–$p$–$m$ relation

Definitions tested: $E=N$, $p=|\vec D|$, and candidate masses
$m_{\rm lin}=N-p$, $m_{\rm pair}=N-|\vec D|_1$ (paired/cancelling
steps), $m_{\rm half}=(N-|\vec D|_1)/2$ (number of cancelling pairs).
Residual $R=E^2-p^2-m^2$ over the exact ensemble (relativistic
relation wants $R=0$):

| $N$ | mass | mean $R$ | RMS $R/E^2$ | fraction exact |
|---|---|---|---|---|
| 8 | $m_{\rm lin}$ | 25.82 | 0.416 | 0.02664 |
| 8 | $m_{\rm pair}$ | 35.34 | 0.573 | 0.02664 |
| 8 | $m_{\rm half}$ | 50.83 | 0.797 | 0.000004 |
| 16 | $m_{\rm lin}$ | 86.20 | 0.351 | 0.00984 |
| 16 | $m_{\rm pair}$ | 122.69 | 0.502 | 0.00984 |
| 16 | $m_{\rm half}$ | 210.67 | 0.823 | 0 |
| 32 | $m_{\rm lin}$ | 270.00 | 0.278 | 0.00356 |
| 32 | $m_{\rm pair}$ | 392.61 | 0.406 | 0.00356 |
| 32 | $m_{\rm half}$ | 842.15 | 0.823 | 0 |

The relation **fails** for every pair/linear mass definition. Algebra:
for $m_{\rm lin}$, $R=2p(N-p)\ge0$, zero only at $p=0$ (rest) or
$p=N$ (axis photon) — the "fraction exact" is exactly
$P(\vec D=0)$ plus the negligible photon lists. The mass the relation
would require, $\sqrt{N^2-p^2}$, exceeds $m_{\rm lin}$ by factor
$\sqrt{(1+\beta)/(1-\beta)}$, $\beta=p/N$: 1.11 at $\beta=0.1$,
1.29 at 0.25, 1.73 at 0.5, 2.65 at 0.75, 4.36 at 0.9, 14.1 at 0.99.
Even at low $\beta$ the error is first-order ($m_{\rm lin}/N=1-\beta$
vs required $1-\beta^2/2$).

Pair count is not even a function of $(E,p)$: at $N=9$,
$\vec D=(3,0,0)$ and $\vec D=(2,2,1)$ both have $p=3$ but paired
steps 6 vs 4. Conversely at $N=5$, $\vec D=(3,0,0)$ ($p=3$) and
$\vec D=(1,1,1)$ ($p=1.732$) have the same paired count 2 but
different $p$. So no mass defined from cancelling pairs can satisfy
$E^2=p^2+m^2$ in general.

What the model does give exactly is *linear* bookkeeping: with
$p_1=|\vec D|_1$, $E=p_1+m_{\rm pair}$. And $E^2=p^2+m^2$ holds if
$m:=\sqrt{N^2-p^2}$ by definition — but that $m$ is generally
irrational, is not a pair count, and depends on direction through
$p$; it is a tautology, not a derived invariant mass. (Likewise
$v=p/E$ holds by construction of the definitions.)

## Verdicts

1. **Isotropy:** statistical only. Bulk direction moments match
   isotropic to ~$10^{-3}$ for $N\ge16$ (CLT), but exact speed shells
   are strongly anisotropic and the speed cap is direction-dependent
   at every $N$ — preferred axes are built in.
2. **Waves:** periodic/helical sequences exist and are spectrally
   clean (FFT peak exactly at the period, ~98% fundamental for large
   square loops), but wavelength grows with the momentum proxy
   ($\lambda p=t^2$), opposite to de Broglie. Periodicity is imposed,
   not emergent — the model has no dynamics.
3. **Speed quantization:** real at finite $N$ — discrete speeds,
   parity constraint, smallest nonzero $\sim1/N$–$\sqrt2/N$, coarse
   gaps near $0$ (relative) and near $c$. Speed magnitudes densify as
   $N\to\infty$; the non-axis speed cap does not go away.
4. **$E^2=p^2+m^2$:** fails for $m=N-|\vec D|$, paired steps, and
   pair count (RMS relative residual 0.28–0.82; exact only at rest
   and for the axis photon). Holds only under the tautological
   definition $m=\sqrt{N^2-p^2}$. The natural exact relation is
   linear: $E=|\vec D|_1+\text{(paired steps)}$.

## Limitations

No dynamics: nothing selects, stabilizes, or transitions between
instruction lists, and there are no interactions, so "particle"
properties beyond kinematics of a prescribed cycle are untested.
Uniform-over-lists is an assumed ensemble; fixed-$\vec D$ composition
depends on ensemble definition (shown above). The scales $a,\tau$
are unspecified, so all results are dimensionless ratios. FFT results
characterize prescribed sequences, not emergent wave behavior.
