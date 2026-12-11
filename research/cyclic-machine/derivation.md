# Cyclic-machine particle theory: formalization and derivation

## 0. Summary verdict

The kinematic core is sound and, in one precise reformulation, exactly
relativistic. The literal identifications "energy = state count $\times\hbar$"
and "rest mass = number of cyclic (cancelling) states" are not.

What survives is this: a word of $N$ instructions with net displacement
$D\in\mathbb Z^3$ (in step units) defines a dimensionless 4-vector
$(N,D)$. If one *defines*

$$
E = N\varepsilon,\qquad
\mathbf p = \frac{\varepsilon}{c}\,D,\qquad
mc^2 = \varepsilon\sqrt{N^2-|D|^2},
\qquad \varepsilon := \frac{\hbar}{\tau}=\frac{\hbar c}{a},
$$

then $E^2=p^2c^2+m^2c^4$ holds *exactly*, the average velocity satisfies
$\mathbf v=\mathbf p c^2/E=cD/N$, and $m$ is the Lorentz-invariant
(spacetime-interval) length of one cycle. But then mass is **not** a count of
cancelling states; it is $\sqrt{N^2-|D|^2}$, and the theory only describes a
fixed particle species if dynamics enforces $N^2-|D|^2=M^2=\text{const}$.
Without that constraint, arbitrary words give arbitrary masses, the model has
a preferred frame, quantized velocities/energies with a minimum nonzero
energy $\varepsilon=\hbar c/a$, no uncertainty principle, no spin/charge/
statistics, and no interaction dynamics. Those are obstructions to it being a
complete particle theory, not to it being a consistent relativistic
kinematical encoding.

---

## 1. Precise definitions

### 1.1 Words, steps, counts

A particle state is a cyclic word $W$ of length $N\ge1$ over the alphabet
$\{R,L,U,Dn,F,B\}$ (write $Dn$ for "down" to avoid clashing with the
displacement $D$), i.e. an element of $\{R,L,U,Dn,F,B\}^N$ modulo cyclic
rotation. Each instruction is executed in one tick of duration $\tau$ and
moves the particle by one step of length $a$ along an axis:

$$
R\mapsto +a\hat x,\; L\mapsto -a\hat x,\;
U\mapsto +a\hat y,\; Dn\mapsto -a\hat y,\;
F\mapsto +a\hat z,\; B\mapsto -a\hat z .
$$

The step speed is

$$
c:=\frac{a}{\tau}.
$$

Calling this $c$ is a *definition* inside the model; identifying it with the
physical speed of light is an additional physical postulate (it then fixes
$a=c\tau$: step length and tick cannot be chosen independently).

Let the instruction counts be $n_{+x},n_{-x},n_{+y},n_{-y},n_{+z},n_{-z}\ge0$
(e.g. $n_{+x}=n_R$, $n_{-x}=n_L$). Then

$$
N=\sum_{\text{axes }i}\bigl(n_{+i}+n_{-i}\bigr),
\qquad
D_i := n_{+i}-n_{-i}\quad(i=x,y,z),
\qquad
D:=(D_x,D_y,D_z)\in\mathbb Z^3 .
$$

$D$ is the net displacement per cycle in step units; the actual displacement
per cycle is $aD$, and the cycle period is $T=N\tau$.

Two derived counts will matter:

- **Unpaired (motion) count, $L^1$ version:**
  $\;L:=\lVert D\rVert_1=|D_x|+|D_y|+|D_z|$, the number of instructions left
  after cancelling opposite pairs axis by axis.
- **Paired (cyclic/internal) count:**
  $\;P:=N-L=\sum_i 2\min(n_{+i},n_{-i})$, the number of instructions that
  belong to a cancelling opposite pair on their axis. $P$ is even.

Note already the fork in the road: $|D|$ (Euclidean) and $L=\lVert D\rVert_1$
differ as soon as motion has components on two axes. Relativity will want
$|D|$; "counting motion states" naively gives $L$. Much of what follows is
that mismatch.

### 1.2 Realizability and parity

**Proposition 1.** $(N,D)$ arises from some word iff

$$
\lVert D\rVert_1\le N
\qquad\text{and}\qquad
N-\lVert D\rVert_1\ \text{is even}.
$$

*Proof.* Necessity: $|D_i|\le n_{+i}+n_{-i}$, sum over $i$; and
$N-L=P$ is a sum of even numbers. Sufficiency: take
$n_{\pm i}=\max(\pm D_i,0)$ (using $L$ instructions), then add
$(N-L)/2$ cancelling pairs $RL$ anywhere. $\square$

**Corollary.** $M^2:=N^2-|D|^2$ is always a nonnegative **even** integer.

*Proof.* $|D|\le\lVert D\rVert_1\le N$ gives nonnegativity. Mod 2,
$|D|^2=\sum D_i^2\equiv\sum|D_i|=L\equiv N$, so
$M^2\equiv N^2-N=N(N-1)\equiv0\pmod2$. $\square$

So the invariant $\sqrt{N^2-|D|^2}$ can be $0,\sqrt2,2,\sqrt6,\sqrt8,\sqrt{10},
\dots$ but never $1$ or $\sqrt3$. In particular there is no $N=1$ rest state
and the lightest massive rest word is $LR$ with $N=2$, $D=0$, $M=2$.

### 1.3 Average velocity (the one unconditional theorem)

**Proposition 2.** The cycle-averaged velocity is

$$
\boxed{\;\mathbf v=\frac{aD}{N\tau}=c\,\frac{D}{N}\;}
\qquad\text{so}\qquad |\mathbf v|=c\frac{|D|}{N}\le c,
$$

with $|\mathbf v|=c$ iff all $N$ instructions are identical (same axis, same
sign). The instantaneous velocity always has magnitude exactly $c$ and is
axis-aligned; $\mathbf v$ is its time average.

*Example.* $RRRRLLL$: $N=7$, $D=(1,0,0)$, $\mathbf v=(c/7)\hat x$. ✓ The
claim "$RRRRLLL$ moves at $c/7$" is exactly right — as an average. The
particle itself never moves at $c/7$; it moves at $\pm c$ along $x$ and its
position oscillates with excursion up to $4a$ within the cycle.

Note $|\mathbf v|<c$ does **not** require any cancelling pairs in 3D:
$RU$ has $P=0$ (no cancellations) but $\mathbf v=\tfrac c2(1,1,0)$,
$|\mathbf v|=c/\sqrt2$. Direction *changes*, not just cancellations, make the
average subluminal. This already breaks "cyclic states = rest mass, motion
states = momentum" as a partition of the word: in $RU$ every state is a
"motion state", yet the average motion is timelike.

### 1.4 Degeneracies the definitions must resolve

1. **Repetition.** $W$ and $W^q$ ($W$ repeated $q$ times) trace the same
   trajectory with $(N,D)\to(qN,qD)$: same $\mathbf v$, but any
   count-based $E,\mathbf p,m$ scale by $q$. E.g. $R$ vs $RRRR$;
   $LR$ vs $LRLR$. Either repetitions are distinct states (multiplicity is
   physical, like $q$ bound copies / a harmonic), or one must quotient by
   primitivity (take the minimal period). The theory as stated does not say.
2. **Order.** Counts determine $(N,D)$ but not the trajectory: $RRLL$ and
   $RLRL$ both have $N=4$, $D=0$, but spatial excursions $2a$ vs $a$.
   Any observable built only from $(N,D)$ is blind to order; order must
   either be an internal-state label or be quotiented out.
3. **Phase.** Cyclic rotation = choice of starting tick = internal phase.
   Fine as a phase, but then "the particle's position" is only defined
   relative to that phase.

---

## 2. Dimensional analysis: $E=N\hbar$ is not an energy

$N$ is dimensionless and $[\hbar]=\text{energy}\times\text{time}$
(action). So $E=N\hbar$ is dimensionally inconsistent; "$\hbar$ per state"
must really be an energy per state,

$$
\varepsilon \;=\; \frac{\hbar}{\tau}\;=\;\frac{\hbar c}{a},
\qquad\text{so}\qquad E=N\varepsilon=N\frac{\hbar}{\tau}.
$$

That is, each state contributes $\hbar$ of *action per tick*, or equivalently
the phase $E\tau/\hbar=N$ radians per tick. The natural companion units are

$$
\text{momentum unit: }\frac{\hbar}{a}=\frac{\varepsilon}{c},
\qquad
\text{mass unit: }\frac{\hbar}{ac}=\frac{\varepsilon}{c^2}.
$$

Scale consequence: if $a$ is the Planck length, $\varepsilon$ is the Planck
energy and $LR$ has mass $2\,m_{\text{Planck}}$. If instead $LR$ is to be the
electron ($m=2\hbar/(ac)$), then $a=2\hbar/(m_ec)$, twice the reduced Compton
wavelength, and the lightest photon-like word $R$ has
$E=\hbar c/a=\tfrac12 m_ec^2$ — there are no low-energy photons, only
harmonics $q\cdot\tfrac12m_ec^2$ from $R^q$. In general the model predicts a
**minimum nonzero energy $\varepsilon=\hbar c/a$** and energy quantization in
units of $\varepsilon$. Making $\varepsilon$ tiny (to match observed
near-continuous spectra) forces $a=\hbar c/\varepsilon$ huge, contradicting a
microscopic step. The only escape is to decouple the energy unit from
$\hbar/\tau$: postulate $E=NE_0$, $\mathbf p=(E_0/c)D$ with $E_0$ a free
small constant. Dispersion (below) still works, but "$\hbar$ per state" is
then abandoned and $E_0\tau/\hbar\ll1$ is an unexplained small phase per tick.

---

## 3. Candidate definitions of $E$, $\mathbf p$, $m$, and the dispersion test

Throughout, $\varepsilon=\hbar/\tau=\hbar c/a$. Test:
$E^2\stackrel?=p^2c^2+m^2c^4$, i.e. in units of $\varepsilon^2$,
$(E/\varepsilon)^2-(pc/\varepsilon)^2-(mc^2/\varepsilon)^2\stackrel?=0$.

### Interpretation A — literal counts (paired states = mass)

$$
E=N\varepsilon,\qquad \mathbf p=\frac{\hbar}{a}D,\qquad mc^2=P\varepsilon,
\quad P=N-\lVert D\rVert_1 .
$$

(Here $\mathbf p$ is already the charitable vector version; see §3.5 for the
scalar "motion count" version.) The defect is exact:

$$
\frac{E^2-p^2c^2-m^2c^4}{\varepsilon^2}
= N^2-|D|^2-P^2
= 2PL+\bigl(L^2-|D|^2\bigr)\ \ge\ 2PL\ \ge\ 0,
$$

using $N=P+L$ and $L^2-|D|^2=2\sum_{i<j}|D_iD_j|\ge0$.
In 1D ($L=|D|$): defect $=2|D|P\,\varepsilon^2$.

**Verdict: fails** except at the endpoints $D=0$ (pure rest, e.g. $LR$:
$E=mc^2=2\varepsilon$ ✓) and $P=0$ with axis-aligned $D$ (pure lightlike,
e.g. $R$: $E=pc=\varepsilon$, $m=0$ ✓). Every genuinely moving massive word
violates it; e.g. $RRRRLLL$ ($N=7$, $|D|=1$, $P=6$):
$E^2-p^2c^2-m^2c^4=(49-1-36)\varepsilon^2=12\varepsilon^2\ne0$.
And $RU$ ($N=2$, $P=0$, $|D|=\sqrt2$) is "all motion states" yet
$E^2-p^2c^2=2\varepsilon^2\ne0$: not massless.

No constant rescaling fixes A: with $E=\alpha N\varepsilon$,
$pc=\beta|D|\varepsilon$, $mc^2=\gamma P\varepsilon$, rest ($D=0,P=N$) forces
$\alpha=\gamma$ and lightlike ($P=0$, $|D|=N$) forces $\alpha=\beta$; then
the middle still fails by the defect above. Likewise defining mass per
*pair*, $mc^2=\tfrac P2\varepsilon$, breaks even the rest case
($LR$: $E=2\varepsilon\ne mc^2=\varepsilon$) unless $E$ is also halved, which
is the rescaling just ruled out.

A also has the wrong Newtonian limit. Fix $P$ (fixed "mass") in 1D and vary
$D$: $E=(P+|D|)\varepsilon=\text{const}+c|p|$, so kinetic energy is *linear*
in $|p|$ — massless-like, non-analytic at $p=0$ — and the Hamiltonian
velocity $\partial E/\partial p=\pm c$ contradicts the actual average
velocity $cD/N$ (small when $|D|\ll N$). A particle that on average crawls
at $c/7$ cannot have $dE/dp=c$.

### Interpretation B — invariant mass (the surviving variant)

$$
E=N\varepsilon,\qquad \mathbf p=\frac{\hbar}{a}D,\qquad
\boxed{\;mc^2=\varepsilon\sqrt{N^2-|D|^2}=:\varepsilon M\;}
$$

Then $E^2-p^2c^2-m^2c^4=0$ **exactly, by construction**, and everything
relativistic follows:

- $\mathbf v=\mathbf pc^2/E=cD/N$, matching Proposition 2. (This is the
  non-trivial consistency: the $E,\mathbf p$ definitions reproduce the
  independently derived average velocity via the relativistic relation.)
- $\gamma:=E/(mc^2)=N/M=1/\sqrt{1-|\mathbf v|^2/c^2}$ ✓.
- $\mathbf p=\gamma m\mathbf v$ ✓ (check: $\gamma m\mathbf v
  =\frac NM\cdot\frac{M\varepsilon}{c^2}\cdot\frac{cD}{N}
  =\frac{\varepsilon}{c}D=\mathbf p$).
- Geometric meaning: one cycle is a polygonal worldline segment from
  $(0,0)$ to $(N\tau,aD)$; its proper time is
  $\Delta\tau_{\text{proper}}=\sqrt{(N\tau)^2-|aD|^2/c^2}=M\tau$.
  So $M$ is the **proper tick count** of the cycle, and $mc^2=\varepsilon M$
  says rest energy is $\varepsilon$ per proper tick. At rest $M=N=P$,
  recovering "cyclic states = mass" *in the rest frame only*. In general
  (1D) $M=\sqrt{P(P+2|D|)}$, and in 3D
  $M^2=P^2+2PL+2\sum_{i<j}|D_iD_j|$: motion *amplifies* the contribution of
  the internal states (equivalently, the internal clock is time-dilated:
  lab period $N\tau$ vs proper period $M\tau$).

**Cost.** $M$ is not a count of anything in the word; it is a derived
invariant. And for a *species* of fixed mass, allowed words must satisfy the
constraint

$$
N^2-|D|^2=M_0^2\qquad(M_0\ \text{fixed}),
$$

which most words violate. The constraint is Diophantine and sparse:
for $M_0=2$ ($LR$ at rest), moving representatives include $RRU$
($N=3$, $D=(2,1,0)$, $|\mathbf v|=\sqrt5\,c/3$, $\gamma=3/2$) — note $P=0$:
a massive particle with *zero* cancelling pairs — but there is no
representative with, say, $|\mathbf v|=c/2$. Velocities are exactly the
rational vectors $D/N$ on the hyperboloid $N^2-|D|^2=M_0^2$: dense only in
the limit $M_0\to\infty$ (large words), where the model approximates
continuous relativity with corrections $O(1/M_0)$.

Also, not every word has a rest representative: $RU$ has $M=\sqrt2$, and a
rest word would need $N=M=\sqrt2\notin\mathbb Z$. So either such words are
forbidden, or "rest mass" exists without a rest state — i.e. the model's
state space is not closed under boosts to the rest frame. Rest
representability forces $M_0$ to be an even integer (Corollary, §1.2).

### Interpretation C — keep $m$ from pairs, fix $E$ instead

$$
mc^2=P\varepsilon,\qquad \mathbf p=\frac\hbar a D,\qquad
E:=\sqrt{p^2c^2+m^2c^4}=\varepsilon\sqrt{|D|^2+P^2}.
$$

Dispersion holds by construction, but $E\ne N\varepsilon$ (energy is no
longer proportional to state count), and the Hamiltonian velocity
$\mathbf pc^2/E=cD/\sqrt{|D|^2+P^2}$ disagrees with the machine's actual
average velocity $cD/N$ except at endpoints. The word's own clock
($T=N\tau$) is then unrelated to its energy. Less natural than B.

### Interpretation D — Newtonian / $\gamma m\mathbf v$ momentum with pair mass

With $mc^2=P\varepsilon$ and $\mathbf v=cD/N$:

- $\mathbf p=m\mathbf v$: $pc=P|D|\varepsilon/N$; dispersion defect
  $N^2-P^2|D|^2/N^2-P^2\ne0$ generically.
- $\mathbf p=\gamma m\mathbf v$ with $\gamma=N/\sqrt{N^2-|D|^2}$:
  $\sqrt{p^2c^2+m^2c^4}=PN\varepsilon/\sqrt{N^2-|D|^2}\ne N\varepsilon$
  unless $P=\sqrt{N^2-|D|^2}$ (endpoints only).

So there is a **trilemma**: of (i) $\mathbf v=cD/N$, (ii) $E=N\varepsilon$
with $\mathbf p=(\hbar/a)D$, (iii) $mc^2=P\varepsilon$, (iv) relativistic
dispersion with $\mathbf p=\gamma m\mathbf v$ — one must drop (iii).
B drops (iii) and keeps the rest; that is the unique charitable repair.

### 3.5 Scalar "motion count" momentum

If momentum magnitude is the unpaired count, $pc=L\varepsilon$
($L=\lVert D\rVert_1$), direction is undefined/lost ($R$ and $L$ have the
same scalar; $RU$ would need $|\mathbf p|$ corresponding to speed
$pc^2/E=c$, contradicting $|\mathbf v|=c/\sqrt2$), and with $mc^2=P\varepsilon$
the defect is $N^2-L^2-P^2=2PL\ge0$, again zero only at endpoints.
Momentum must be the vector $D$, with Pythagorean composition across axes —
i.e. "motion states" contribute as vectors that can partially cancel in
quadrature, not as a scalar count.

### 3.6 Worked examples (units $\varepsilon$; $M=\sqrt{N^2-|D|^2}$)

| word | $N$ | $D$ | $P$ | $\mathbf v/c$ | $E$ | $pc$ | $mc^2$ (A: $P$) | $mc^2$ (B: $M$) | A defect |
|---|---|---|---|---|---|---|---|---|---|
| $R$ | 1 | $(1,0,0)$ | 0 | $(1,0,0)$ | 1 | 1 | 0 | 0 | 0 |
| $LR$ | 2 | $(0,0,0)$ | 2 | $0$ | 2 | 0 | 2 | 2 | 0 |
| $RRRRLLL$ | 7 | $(1,0,0)$ | 6 | $(1/7,0,0)$ | 7 | 1 | 6 | $\sqrt{48}\approx6.93$ | $12$ |
| $RU$ | 2 | $(1,1,0)$ | 0 | $(\tfrac12,\tfrac12,0)$ | 2 | $\sqrt2$ | 0 | $\sqrt2$ | $2$ |
| $RRU$ | 3 | $(2,1,0)$ | 0 | $(\tfrac23,\tfrac13,0)$ | 3 | $\sqrt5$ | 0 | $2$ | $4$ |

$RRU$ vs $LR$ is the cleanest illustration of B: same mass $2\varepsilon/c^2$,
$\gamma=3/2$, no cancelling pairs at all in the moving representative.

---

## 4. Dispersion $\omega(\mathbf k)$, de Broglie, uncertainty

### 4.1 Dispersion

With $E=\hbar\omega$, $\mathbf p=\hbar\mathbf k$: interpretation B gives
$\omega=N/\tau$, $\mathbf k=D/a$, and on the fixed-mass hyperboloid

$$
\omega(\mathbf k)=\sqrt{c^2|\mathbf k|^2+\omega_0^2},
\qquad \omega_0=\frac{M_0}{\tau}=\frac{mc^2}{\hbar},
$$

the Klein–Gordon dispersion, with group velocity
$\nabla_{\mathbf k}\omega=c^2\mathbf k/\omega=\mathbf v$ ✓ and phase
velocity $\omega/|\mathbf k|=c^2/|\mathbf v|>c$ (standard, harmless).
Caveats: $(\omega,\mathbf k)$ live on the lattice
$\frac1\tau\mathbb Z\times\frac1a\mathbb Z^3$ intersected with the
hyperboloid and the realizability condition; $|\mathbf k|$ is unbounded
($|D|$ grows with $N$), so $\lambda=2\pi/|\mathbf k|$ can be far below the
step $a$ — no lattice (Brillouin-zone) cutoff, despite $a$ being a
fundamental length. A true lattice theory would alias
$\mathbf k\sim\mathbf k+2\pi\hat x/a$ etc.; the word model does not.

Under interpretation A with $P$ fixed, $\omega=\omega_0+c|\mathbf k|$
(1D): a gapped *linear* dispersion with group velocity $\pm c$ — the
dispersion of a massless particle with an energy offset, not of a massive
particle. With $N$ fixed instead, $\omega$ is constant in $\mathbf k$
(group velocity $0$). A has no regime giving Klein–Gordon.

### 4.2 de Broglie wavelength vs machine period

$\lambda=h/p=2\pi a/|D|$ ($D\ne0$). Compare machine scales: spatial
displacement per cycle $|aD|$, period $T=N\tau$.

$$
\frac{\lambda}{|aD|}=\frac{2\pi}{|D|^2},
\qquad
\frac{E}{h/T}=\frac{N\varepsilon}{2\pi\hbar/(N\tau)}=\frac{N^2}{2\pi}.
$$

So $\lambda$ is **not** the spatial repeat of the machine, and $E$ is not
$h$ over the machine period; both are off by factors involving $N$ or $|D|$
squared. The alternative reading "one cycle = one quantum oscillation",
$E=h/T=2\pi\hbar/(N\tau)\propto1/N$, makes energy *decrease* with state
count (contradicting the founding claim) and, paired with
$p=h/|aD|$, gives $E<pc$ always (since $|D|\le N$): imaginary mass.
In interpretation B the correct statement is: phase advances by
$E\tau/\hbar=N$ rad per tick and $\mathbf p\cdot(a\hat x)/\hbar=D_x$ rad
per step in $x$; the de Broglie wave is the phase wave of the 4-vector
$(N,D)$, not the literal repetition of the word. The word period $N\tau$
is the *internal clock* period (proper period $M\tau$), whose frequency
$1/(M\tau)$ is related to $mc^2/\hbar=M/\tau$ by $M^2$ — again the
count-vs-frequency inversion. Anyone identifying the internal cycle
frequency with the Compton frequency $mc^2/h$ needs $M^2=2\pi$, impossible;
the model instead has Compton angular frequency $M/\tau$ with internal
cycling at $1/(M\tau)$.

### 4.3 Uncertainty

There is none, as stated. The machine is deterministic: given the word and
phase, position at each tick is exact and $\mathbf p=(\hbar/a)D$ is exact;
$\Delta x\,\Delta p=0$ is allowed. Suggestive numerology exists — flipping
one instruction changes $D$ by $2$ in one component, so momentum resolution
at fixed $N$ is $2\hbar/a$, and position is known only within the cycle
excursion $O(a)$–$O(Na)$, giving products of order $\hbar$ — but this is not
an uncertainty principle: no state space of superpositions, no conjugate
operators, no Fourier pair. To get one, add quantum structure, e.g.

- wavefunction on the lattice $\psi:\ a\mathbb Z^3\to\mathbb C$ with
  $\mathbf p$ the Fourier conjugate (then $\mathbf k$ lives in a Brillouin
  zone and the dispersion must be re-derived, typically
  $\omega\propto\sin(ka/2)$-like for a tight-binding step, not Klein–Gordon
  exactly); or
- number–phase conjugacy for the cycle phase $\phi$ vs $N$
  ($\Delta N\,\Delta\phi\gtrsim\tfrac12$), which is about the internal
  clock, not position–momentum.

Either is a new postulate, not a consequence of the word model.

---

## 5. Interactions: candidate rules and conservation laws

The single-particle kinematics says nothing about interactions. Candidate
rules, in increasing permissiveness:

**Rule 1 — token exchange / suffix swap.** When two particles occupy the
same site at the same tick, they swap suffixes of their words (or arbitrary
subsets of instruction tokens). This conserves the *global count vector*
$(n_{+x},n_{-x},\dots)$ — six separately conserved quantities — hence
conserves $N_{\text{tot}}$ and $D_{\text{tot}}$, hence total $E$ and
$\mathbf p$ under B. But it over-conserves: $RL\to UD$ (reorienting an
internal pair) is forbidden, as is any change of axis composition. Individual
$N_i$ change if swapped suffixes differ in length; equal-length swaps keep
each $N_i$ and change $D_i$, hence change individual masses $M_i$.

**Rule 2 — repartition (concatenation/splitting).** $W_1W_2$ is re-split
into $W_1'W_2'$ at a meeting event. Same conservation as Rule 1 (global
counts), but allows $1\to2$ splitting / $2\to1$ merging if particle number
is allowed to change: e.g. $W\to W' + R$ emits a lightlike quantum.
Total $E,\mathbf p$ conserved automatically; individual masses change
(inelasticity / excitation) unless constrained.

**Rule 3 — local rewrites preserving $(N,D)$.** E.g. $RL\leftrightarrow UD$,
$RRU\leftrightarrow$ (other $N=3$, $D=(2,1,0)$ words are just permutations).
Conserves $E,\mathbf p,m$ per particle under B; changes internal
orientation/order only. This is the minimal rule that lets internal state
change without violating conservation.

**Rule 4 — rewrites preserving only totals $(N_{\text{tot}},D_{\text{tot}})$.**
The general $E$–$\mathbf p$-conserving dynamics under B. Note the system
invariant mass $M_{\text{sys}}=\sqrt{N_{\text{tot}}^2-|D_{\text{tot}}|^2}$
is then automatically conserved, while $\sum_i M_i$ is not — exactly as in
relativity (binding energy / mass defect is representable).

Constraints any rule must face:

- **Species constraint.** If particles must keep fixed $M_0$ (elastic,
  same species), transitions must satisfy $N_i^2-|D_i|^2=M_{0,i}^2$ for each
  $i$ plus total conservation — a sparse Diophantine system; many
  kinematically expected collisions (e.g. small-angle scattering at
  arbitrary angle) have *no* exact representative for small $M_0$, only
  approximate ones for large words. Realistic dynamics therefore needs
  either large $N$ (continuum limit) or mass-changing (inelastic) channels.
- **Locality/synchronization.** Words have different periods $N_i\tau$;
  interaction requires a common tick and coincident position, i.e. a
  phase-alignment condition. Nothing in the model defines position between
  ticks or enforces that exchanges are local rather than action-at-a-distance
  token swaps.
- **Missing quantum numbers.** No charge, spin, or statistics. (A word like
  $RULD$ traces a loop and could be *declared* spin-like; reversal/complement
  $R\leftrightarrow L$ etc. gives $D\to-D$, a candidate antiparticle/time
  reversal. But no transformation law, no spin-statistics, no Pauli
  exclusion follows from the definitions.) Angular momentum is likewise
  undefined: internal excursion shape carries no defined $\mathbf J$, so its
  conservation cannot even be stated.
- **Preferred frame.** $(N,D)$ are integers in the machine frame. A boost
  sends $N\to\gamma(N-\beta D_x)$, generically non-integer: the state space
  is not Lorentz-invariant, only asymptotically so for $N,M_0\gg1$.
  Exact Lorentz invariance is therefore false in the model; it is an
  emergent/approximate symmetry of large words, with a preferred lattice
  frame in principle detectable via the velocity/energy quantization and
  the minimum energy $\varepsilon$.

### A genuinely promising reconstruction (for completeness)

Read a word not as the particle but as one *path* in a sum over paths:
superpose all words with amplitude weights (e.g. a phase per step and a
factor per direction reversal). In 1+1 dimensions this is Feynman's
checkerboard model, where mass arises precisely from reversal
("cyclic") events and Klein–Gordon/Dirac dispersion emerges in the
continuum limit; quantum-walk / Dirac cellular-automaton models are the
3D analogues. In that reading, "rest mass from cyclic states" becomes
"mass from reversal rate", uncertainty and interference come from the
superposition, and the single-word obstructions above are bypassed because
$(N,D)$ label paths, not particles. But that is a different, quantum
theory built on top of the word idea — it needs amplitudes, a Hilbert
space, and a continuum limit, none of which the classical cyclic machine
provides.

---

## 6. Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1 | Particle = cyclic list of $L/R/U/D/F/B$, step $a$ per tick $\tau$, $c=a/\tau$ | **Consistent definition.** Instantaneous speed is always $c$; identifying $a/\tau$ with physical light speed is an extra postulate fixing $a=c\tau$. |
| 2 | Average velocity = displacement/$N$ per cycle; $RRRRLLL$ gives $c/7$ | **True exactly** (Prop. 2): $\mathbf v=cD/N$. It is a time average; instantaneous velocity is $\pm c$ axis-aligned. |
| 3 | $E$ proportional to state count $N$, "$\hbar$ per state" | **Dimensionally wrong as stated** ($[\hbar]=$ action). Repaired: $E=N\hbar/\tau=N\hbar c/a$. Then energy is quantized in units of $\varepsilon=\hbar c/a$ with minimum nonzero $\varepsilon$ — a scale dilemma (§2) unless the energy unit is decoupled from $\hbar/\tau$, abandoning the claim. |
| 4 | Momentum = motion states | **Only as a vector:** $\mathbf p=(\hbar/a)D$. Scalar unpaired count $L=\lVert D\rVert_1$ fails (direction loss, $RU$ counterexample, defect $2PL\varepsilon^2$). |
| 5 | Rest mass = cyclic/cancelling states, e.g. $LR$ pair | **False in general; true only at rest.** $mc^2=P\varepsilon$ violates dispersion by $\bigl(2PL+L^2-|D|^2\bigr)\varepsilon^2$, gives linear-in-$p$ kinetic energy and $dE/dp=\pm c\ne\mathbf v$. Counterexamples: $RU$, $RRU$ have $P=0$ but are timelike/massive. $LR$ itself is fine ($m c^2=2\varepsilon$). |
| 6 | $E^2=p^2c^2+m^2c^4$ | **Exact iff** $mc^2=\varepsilon\sqrt{N^2-|D|^2}$ (interpretation B), i.e. mass = invariant/proper-tick count, not cancelling-state count. Then $\gamma=N/M$, $\mathbf p=\gamma m\mathbf v$, $\mathbf v=\mathbf pc^2/E$ all hold. Fixed species requires the constraint $N^2-|D|^2=M_0^2$, with sparse Diophantine allowed velocities. |
| 7 | de Broglie $\lambda=h/p$ vs machine period/repeat | $\lambda=2\pi a/|D|$, **not** the spatial repeat $|aD|$ (ratio $2\pi/|D|^2$); $E\ne h/T$ (ratio $N^2/2\pi$). The "$E=h/T$" reading inverts the $N$-dependence and gives imaginary mass. |
| 8 | Uncertainty | **Absent.** Deterministic word+phase gives exact position and momentum. Requires added quantum structure (superposition/Fourier conjugacy). |
| 9 | Interactions via state exchange | **Workable as a postulate:** token exchange/repartition conserves global counts, hence $E,\mathbf p$ (and system invariant mass), but over-conserves (six axis counts), needs locality/phase rules, and fixed-species elasticity is Diophantine-sparse. No charge/spin/statistics/angular momentum defined. |
| 10 | Exact Lorentz invariance | **False.** Integer $(N,D)$ + preferred lattice frame; boosts leave the state space; some words ($M=\sqrt2$) have no rest representative. Recovered only approximately for $N,M_0\gg1$. |

## 7. Bottom line

Keep: the word, $(N,D)$, $\mathbf v=cD/N$, $E=N\varepsilon$,
$\mathbf p=(\hbar/a)D$. Replace: "mass = cyclic-state count" with
"$mc^2=\varepsilon\sqrt{N^2-|D|^2}$ = $\varepsilon\times$ proper ticks per
cycle", and add the species constraint $N^2-|D|^2=M_0^2$ plus an interaction
rule conserving $(N_{\text{tot}},D_{\text{tot}})$. The result is an exact,
if heavily quantized and frame-dependent, encoding of relativistic
single-particle kinematics — a lattice of timelike/lightlike polygonal
worldlines. It is not yet a particle *theory*: dynamics, quantum
superposition/uncertainty, spin/charge/statistics, the energy-scale
($\varepsilon$) problem, and emergent Lorentz invariance all remain to be
supplied, most plausibly via the sum-over-words (checkerboard/quantum-walk)
reconstruction rather than the single classical word.
