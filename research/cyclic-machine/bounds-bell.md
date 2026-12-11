# Cyclic-machine particle theory: literature bounds + Bell test

Theory under test: a particle is a cyclic instruction list (L/R/U/D/F/B) executed
one step per discrete tick on a lattice; claims: (i) the photon may have a rest
mass / travel slower than $c$; (ii) Bell inequalities only show that interaction
destroys the hidden variables.

**Verdict up front.** (i) A photon rest mass / subluminal drift is not excluded
in principle, but is squeezed to $m_\gamma<10^{-18}\,\mathrm{eV}/c^2$ (PDG adopted
limit) and any energy-dependent slowing to a linear-dispersion scale
$>10\,E_{\rm Pl}$; a Planck-scale lattice with purely quadratic corrections
survives easily, an $O(1)$ linear (Planck-scale) correction does not.
(ii) Claim (ii) is false as stated: destruction of the hidden state *by/after*
a local interaction does not evade Bell. A local cyclic machine, however
violently its list is destroyed on measurement, obeys $|S_{\rm CHSH}|\le 2$.
Getting $S>2$ requires exactly one of: postselection on surviving/coincident
trials (detection loophole), measurement dependence
$\rho(\lambda|x,y)\ne\rho(\lambda)$ (superdeterminism/retrocausal correlation
of list with settings), or nonlocal influence of one wing's interaction on the
other wing (e.g. instantaneous rewrite on a global tick). Those are three
different, named, experimentally constrained loopholes — not a generic
consequence of "interaction destroys hidden variables."

Reproducible model: `bell.py` in this directory (output quoted below).

---

## 1. Photon mass / "photon travels slower"

"Slower" splits into physically distinct claims, with different bounds:

### 1a. Proca rest mass $m_\gamma>0$
Dispersion $E^2=p^2c^2+m_\gamma^2c^4$, group velocity
$v/c=\sqrt{1-m_\gamma^2c^4/E^2}\approx 1-\tfrac12(m_\gamma c^2/E)^2$,
and static fields Yukawa-suppressed beyond $\lambda_C=\hbar/(m_\gamma c)$.

- **PDG adopted limit: $m_\gamma<1\times10^{-18}$ eV/$c^2$**
  (Ryutov 2007, MHD of solar wind), S. Navas et al. (PDG),
  *Phys. Rev. D* **110**, 030001 (2024), photon listing:
  https://pdg.lbl.gov/2024/listings/rpp2024-list-photon.pdf
  Live listing (same adopted value, plus newer non-adopted entries):
  https://pdgprod.lbl.gov/pdgprod/pdgLive/DataBlock.action?node=S000M
- Consequences (computed in `bell.py` §6): $\lambda_C>1.97\times10^{11}$ m
  $=1.32$ AU; $1-v/c<5.0\times10^{-37}$ at $E=1$ eV and
  $<5.2\times10^{-58}$ at $E=31$ GeV. So at the PDG limit a "massive photon"
  is slower than $c$ by an amount no time-of-flight experiment will ever see;
  the bound comes from the *range of static fields*, not photon speed.
- Much tighter numbers exist in the same PDG table but are **not adopted**
  (model-dependent astrophysics): e.g. $<10^{-26}$ eV (Adelberger et al. 2007,
  Proca galactic field), $<3\times10^{-27}$ eV (Chibisov 1976, galactic field),
  FRB dispersion $<2.1\times10^{-15}$ eV at 68% CL (Wang 2023). Quote the
  $10^{-18}$ eV figure as *the* limit; anything stronger must carry its
  assumptions.
- Caveat for the cyclic machine: the PDG bound applies if the machine's
  effective mass is a genuine Proca mass (Yukawa static field + above
  dispersion). A machine that merely drifts slower (transverse steps in the
  cycle) without modifying static fields evades 1a but is then bound by
  1b/1c instead — it must say which it is.

### 1b. Energy-dependent speed (vacuum dispersion / Lorentz violation)
Parametrised by $E^2\approx p^2c^2[1\mp(E/E_{{\rm QG},n})^n]$, $n=1$ linear,
$n=2$ quadratic; high-energy photons delayed (subluminal) or advanced
(superluminal) over cosmological baselines.

- Fermi-LAT, GRB 090510 ($z=0.903$, 31 GeV photon $\sim$0.83 s after trigger):
  linear scale $>1.2\,E_{\rm Pl}$ (Abdo et al., *Nature* **462**, 331 (2009);
  record: https://cris.fau.de/publications/231538657/ ), where
  $E_{\rm Pl}=1.22\times10^{19}$ GeV.
- Fermi-LAT four-GRB analysis (Vasileiou et al. 2013), subluminal, 95% CL,
  no source-intrinsic dispersion assumed:
  $E_{{\rm QG},1}>7.6\,E_{\rm Pl}=9.3\times10^{19}$ GeV,
  $E_{{\rm QG},2}>1.3\times10^{11}$ GeV.
  http://arxiv.org/abs/1305.3463
- LHAASO, GRB 221009A (0.2–13 TeV afterglow), 95% CL:
  $E_{{\rm QG},1}>10\,E_{\rm Pl}=1.22\times10^{20}$ GeV,
  $E_{{\rm QG},2}>6\times10^{-8}E_{\rm Pl}=7.3\times10^{11}$ GeV
  (quadratic bound improved 5–7× over previous best).
  https://arxiv.org/abs/2402.06009v1
  Independent analysis of the same burst: $E_{{\rm QG},1}>14.7\times10^{19}$ GeV
  subluminal ($6.5\times10^{19}$ superluminal),
  $E_{{\rm QG},2}>12.0\times10^{11}$ GeV subluminal
  ($7.2\times10^{11}$ superluminal), 95% CL, maximum-likelihood.
  https://arxiv.org/pdf/2312.09079

Implication for a lattice machine: a symmetric lattice dispersion
(e.g. $\omega=(2c/a)\sqrt{\sum_i\sin^2(k_ia/2)}$) has **quadratic**
corrections $\sim(ka)^2\sim(Ea/\hbar c)^2$, i.e. $E_{{\rm QG},2}\sim\hbar c/a$.
The bound $E_{{\rm QG},2}>7.3\times10^{11}$ GeV then only requires
$a\lesssim\hbar c/E_{{\rm QG},2}\approx2.7\times10^{-28}$ m
($\approx1.7\times10^{7}$ Planck lengths, $O(1)$ coefficients ignored) —
a Planck-length lattice passes by ~7 orders of magnitude. But an
**$O(1)$ linear term at the Planck scale is excluded**
($E_{{\rm QG},1}>10\,E_{\rm Pl}$): the instruction cycle must be symmetric
enough (CPT/time-reversal-like) to forbid linear-in-$E$ slowing and
polarisation-dependent (birefringent) speeds, or suppress them by
$\gtrsim10\times$ below Planck-natural size. An asymmetric cycle (e.g.
net chirality in L/R/U/D/F/B pattern coupling to helicity) is exactly the
kind of thing that generates linear/birefringent terms — that is a concrete,
checkable obligation for the theory, not a detail.

Also note the scaling obligation for a "transverse-step" photon: if a fixed
fraction $f$ of steps is transverse, drift speed is $(1-f)c$ at *all*
energies — grossly excluded (see 1c). To mimic a mass, the transverse
fraction must shrink as $f\sim\tfrac12(m_\gamma c^2/E)^2$; to mimic lattice
dispersion, the deficit must grow as $(E/E_{{\rm QG},2})^2$. The cycle
structure must produce one of these scalings, with $m_\gamma$ or $E_{\rm QG}$
inside the bounds above.

### 1c. Preferred frame: constant anisotropy / boost dependence
A lattice + global tick is, literally, a preferred frame (cubic axes +
preferred foliation). It must hide to:

- **Rotation anisotropy of $c$:** modern Michelson–Morley (rotating optical
  cavities, Nagel et al. 2015): $\Delta c/c=(9.2\pm10.7)\times10^{-19}$
  (95% CI) — isotropy of the two-way speed of light at the $10^{-18}$ level.
  https://arXiv.org/abs/1412.6954v1
  (For an optical photon $E\sim1$ eV, quadratic lattice anisotropy
  $\sim(Ea/\hbar c)^2<10^{-18}$ needs only $a\lesssim2\times10^{-16}$ m;
  again Planck-scale $a$ is invisible here. The cavity bound bites
  *dimension-4* SME-type anisotropies — direction-dependent $c$ unsuppressed
  by $E/E_{\rm Pl}$ — which a naive cubic lattice with $O(1)$ axis-vs-diagonal
  speed difference would produce at low energy unless the continuum limit
  restores isotropy. Axis speed $a/\tau$ vs diagonal drift is the first
  thing the machine must get right.)
- **Photon vs gravity speed:** GW170817 / GRB 170817A, delay
  $+1.74\pm0.05$ s over ~40 Mpc bounds
  $-3\times10^{-15}\le(v_{\rm gw}-v_\gamma)/c\le+7\times10^{-16}$.
  https://backend.orbit.dtu.dk/ws/portalfiles/portal/140643095/Abbott_2017_ApJL_848_L13.pdf
  So if the lattice tick defines a maximum speed, photons and gravitons
  must both saturate it to $\sim10^{-15}$.

Summary of §1: photon mass/slowness is a *quantitative* claim with very
little room: $m_\gamma<10^{-18}$ eV/$c^2$ if Proca; linear dispersion scale
$>10\,E_{\rm Pl}$; quadratic $>7.3\times10^{11}$ GeV; anisotropy
$\Delta c/c\lesssim10^{-18}$; $|v_\gamma-v_{\rm gw}|/c\lesssim3\times10^{-15}$.
A Planck-scale, symmetric lattice machine is compatible with all of these;
a macroscopic or asymmetric one is not. The theory owes: lattice spacing
$a$, tick $\tau$ (with $a/\tau=c$ to the above precision), the dispersion
relation derived from the cycle, and a demonstration that linear and
dimension-4 anisotropic terms cancel.

---

## 2. Bell/CHSH: what is actually assumed, and what is measured

CHSH: settings $x,y\in\{0,1\}$, outcomes $A,B\in\{+1,-1\}$,
$E_{xy}=\langle A_xB_y\rangle$,
$S=E_{00}+E_{01}+E_{10}-E_{11}$.

- **Local hidden variables: $|S|\le2$.** Assumptions, exactly:
  (a) *local causality/factorisation*
  $P(A,B|x,y,\lambda)=P(A|x,\lambda)\,P(B|y,\lambda)$;
  (b) *measurement independence* $\rho(\lambda|x,y)=\rho(\lambda)$
  (settings uncorrelated with the hidden state);
  (c) each trial yields one outcome per wing (no postselection on a
  sub-ensemble).
  Note what is **not** assumed: determinism (stochastic local responses are
  included), that $\lambda$ survives measurement, that outcomes pre-exist
  for unperformed measurements in any operational sense, or
  non-disturbance under sequential measurements. Destruction/disturbance
  *during/after* producing the outcome is fully compatible with (a).
- **Quantum mechanics: $|S|\le2\sqrt2\approx2.828$** (Tsirelson), saturated
  by singlet correlations at optimal angles. Algebraic max is 4.
- **Loophole-free experiments** (locality + detection closed simultaneously;
  settings fast/random, spacelike separated from the distant wing):
  - Hensen et al. 2015, electron spins 1.3 km apart, 245 trials:
    $S=2.42\pm0.20$, $p\le0.039$ against local realism (memory allowed).
    https://arxiv.org/abs/1508.05949
  - Giustina et al. 2015, entangled photons: local-realist probability
    $\le3.74\times10^{-31}$ (11.5σ), Eberhard-type inequality.
    https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.115.250401
  - Shalm et al. 2015, entangled photons: $p$ as small as $5.9\times10^{-9}$,
    $2.3\times10^{-7}$ after accounting for setting predictability.
    https://research.physics.illinois.edu/QI/Photonics/papers/My%20Collection.Data/PDF/Strong%20Loophole-Free%20Test%20of%20Local%20Realism.pdf
  - Storz et al. 2023, superconducting circuits, 30 m cryogenic link,
    $>10^6$ trials: $S=2.0747\pm0.0033$, $p<10^{-108}$.
    https://pmc.ncbi.nlm.nih.gov:443/articles/PMC10172133/

So nature gives $S>2$ with all *standard* loopholes closed at once. Any
cyclic-machine account must violate (a), (b), or (c) above — explicitly.

---

## 3. Explicit cyclic-machine model and its CHSH value

Model (`bell.py`): hidden state
$\lambda=(\text{list}_A,\text{phase}_A,\text{list}_B,\text{phase}_B,\text{shared seed})$
from the common past. Alice's output is a (possibly stochastic) function
$A(x,\lambda,\text{local apparatus state})$; Bob's is $B(y,\lambda,\cdot)$.
**Destruction rule:** immediately after producing its output, each wing's
list/phase is erased and replaced (randomly, or by interaction with the
detector). Settings are chosen independently of $\lambda$.

### 3a. Analytic bound — destruction changes nothing
For deterministic responses, per $\lambda$:
$S(\lambda)=A_0(B_0+B_1)+A_1(B_0-B_1)=\pm2$,
since one bracket is 0 and the other $\pm2$. Averaging over
$\rho(\lambda)$ (independent of settings by (b)): $|S|\le2$.
Stochastic local responses: with $a_x=\langle A_x|\lambda\rangle$,
$b_y=\langle B_y|\lambda\rangle\in[-1,1]$,
$S(\lambda)=a_0(b_0+b_1)+a_1(b_0-b_1)\le|b_0+b_1|+|b_0-b_1|
=2\max(|b_0|,|b_1|)\le2$.
Destruction acts *after* $(A,B)$ for this trial exists; it cannot retroactively
change $E_{xy}$. Contextual creation of the outcome by the local interaction
is also covered: fold the detector microstate into $\lambda$; factorisation
(a) is untouched. Sequential-measurement disturbance (measuring $x=0$ destroys
the list so $x=1$ can no longer be measured on the same particle) is real
physics the machine may well explain — but a Bell trial measures each wing
*once*; the counterfactual $A_{1-x}$ enters only through the distribution of
$\lambda$ over trials, which is what (b) controls.

### 3b. Numerics (`python3 bell.py`)
```
1. deterministic local strategies: attainable S = [-2, 2]  max = 2
   stochastic local (grid a_x,b_y in [-1,1]): max |S(lam)| = 2.0
2. cyclic phase machine N=4096: E=[[-0.5,-0.5],[-0.5,0.5]] S=-2.0000
   MC + destruction-after-output: S=-2.0084  (QM singlet: 2.8284)
```
(§2 of the script: shared phase $\phi$ = position in the cycle, Bob carries
$\phi+\pi$, output = sign of projection on the analyser axis, list destroyed
and replaced after output. $|S|=2$ exactly, saturating the local bound,
vs $2\sqrt2$ quantum. No choice of list, phase distribution, or destruction
rule within (a)+(b)+(c) can do better — §3a is a proof, not a fit failure.)

### 3c. The three ways out — each is a named loophole, not "destruction"

**(c′) Postselection / detection loophole.** If "destruction" means some
trials produce no valid outcome and are *discarded*, and survival depends on
$(\lambda,\text{local setting})$, the retained sub-ensemble can violate CHSH
arbitrarily. Explicit model in `bell.py` §3: $\lambda=(x^*,y^*)$ uniform;
Alice clicks iff $x=x^*$, Bob iff $y=y^*$; outputs arranged so retained
products are $+1,+1,+1,-1$:
```
3. postselection fill=0: S_all=1.000  S_retained-only=4.000
   postselection fill=1: S_all=2.000  S_retained-only=4.000
   (each wing clicks 1/2, coincidences 1/4 of trials)
```
Counting all trials (no-click $=0$ or $+1$) restores $S\le2$. This is
precisely the fair-sampling/detection loophole: closing it needs efficiency
$\eta>2(\sqrt2-1)\approx0.828$ for maximally entangled CHSH, relaxed to
$\eta>2/3$ with Eberhard's non-maximally entangled scheme
(https://arxiv.org/pdf/1309.2033) — the route Giustina/Shalm took, and
Hensen/Storz avoid by near-unit readout. A destruction-as-loss machine must
therefore predict *setting-dependent loss* at a level those experiments
exclude; "the interaction destroyed it" only helps if the destroyed trials
are thrown away, and loophole-free tests don't throw them away.

**(b′) Measurement dependence.** If the list distribution is correlated with
the settings, $\rho(\lambda|x,y)\ne\rho(\lambda)$ — e.g. the global tick/
initial conditions coordinate source and setting devices
(superdeterminism), or a retrocausal influence of settings on the list —
$S$ up to 4 is possible locally. Crude mixture (`bell.py` §4): fraction $q$
of trials tailored to settings, rest optimal-local, $S=2+2q$; reaching
$S=2.42$ needs $q=0.21$, $2\sqrt2$ needs $q=\sqrt2-1\approx0.414$ in this
unoptimised model. Optimised models need far less: Hall-type models
reproduce full singlet correlations with $\sim$14% loss of
measurement independence ($\sim$1/15 bit mutual information); see
Friedman et al. 2019, https://arxiv.org/abs/1809.01307v1 .
But note: destruction *at measurement time* cannot create this correlation —
settings in loophole-free tests are chosen spacelike-separated from emission
(fast random generators; Shalm even bounds setting predictability,
$p=2.3\times10^{-7}$ adjusted). The correlation would have to be built into
the lattice's initial state / global tick history. That is a substantive
extra postulate (and must also explain why settings *appear* freely
choosable in every other experiment), not a consequence of interaction.

**(a′) Nonlocal destruction/rewrite.** If Alice's interaction instantly
destroys/rewrites *Bob's* list (e.g. the pair is one machine, or the global
tick updates both wings with knowledge of $x$), then
$B=B(y,x,\lambda)$ and factorisation (a) fails: PR-box correlations $S=4$
are trivially reachable (`bell.py` §5), and $2\sqrt2$ with suitable
stochastic tuning + imposed no-signalling. This is a nonlocal hidden-variable
theory (Bohm-like in structure), with a preferred foliation (the tick) —
legitimate to propose, but it concedes Bell's point rather than refuting it,
and it inherits obligations: exact no-signalling in the marginals, Lorentz
invariance of all observable statistics despite the preferred frame
(§1c bounds), and a dynamics for the rewrite. If instead the destruction
signal propagates at $\le c$ (one lattice cell per tick), spacelike-separated
loophole-free tests outrun it and §3a applies: $S\le2$.

### 3d. Verdict on claim (ii)
"Bell inequalities only show interaction destroys hidden variables" is
incorrect. They show: *no* model with local factorisation, measurement
independence, and complete trial accounting reproduces $S>2$ — regardless of
whether the hidden state is destroyed, disturbed, contextual, or stochastic
on interaction. Destruction is neither necessary nor sufficient for Bell
violation; postselection, measurement dependence, or nonlocality is
necessary (one of the three), and each is separately constrained by the
2015/2023 experiments. A cyclic machine that wants $S=2\sqrt2$ must declare
which of (a′), (b′), (c′) it is, and pay that option's price.

---

## 4. What the theory must specify to be testable

1. $a$, $\tau$, and the derived dispersion $E(\mathbf p)$ per particle type;
   show linear-in-$E$ and dimension-4 anisotropic terms cancel to
   $E_{{\rm QG},1}>10E_{\rm Pl}$, $\Delta c/c\lesssim10^{-18}$.
2. Photon: Proca mass ($<10^{-18}$ eV/$c^2$, Yukawa field) *or* pure
   dispersion/drift (bounds 1b/1c) — and the scaling of transverse-step
   fraction with $E$ that produces it.
3. Bell: which of (a′) nonlocal rewrite, (b′) measurement dependence,
   (c′) postselection — with quantitative predictions (loss rates vs
   setting; setting–$\lambda$ mutual information; rewrite speed/foliation
   and no-signalling proof) that the cited experiments can falsify.
4. No-signalling and emergent Lorentz invariance of *observable* statistics
   despite lattice + tick, to the precisions in §1.

Until 1–4 are supplied, the bounds above are the standing constraints, and
the local destruction model is refuted by $S=2.42\pm0.20$ (Hensen),
$p\le3.74\times10^{-31}$ (Giustina), $p\le2.3\times10^{-7}$ adjusted (Shalm),
$S=2.0747\pm0.0033$, $p<10^{-108}$ (Storz) — all with $S\le2$ the hard ceiling
for the model as stated.
