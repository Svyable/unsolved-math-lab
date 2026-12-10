# The positive HZ defect constant: verification, exact cancellation, and the open realizability gap

2026-12-10. Follow-up to PR #40 (`RENEWAL-GAP-IDENTITY.md`, commit
`4b03aaf06818ad84dd3a3f69f624a9e380bf6ff5`). Written derivation plus exact
rational replay; no Lean certification, no improved Erdős #30 bound, no
novelty claim, no submission. The inverse theorem in
`BOUNDARY-RENEWAL-INVERSE.md` is a research input, not a kernel-certified
premise. Current benchmark: Umaru's $2\sqrt2/3$ (Tao catalog,
https://teorth.github.io/optimizationproblems/constants/5a.html).

## 0. Status in one paragraph

**No strictly positive defect constant $c^*>0$ is established here.** The
original plan for this burner — derive $c^*$ from a direct comparison of
the HZ endpoint weights against the renewal profile — is closed by PR #40:
the two HZ endpoint penalties account for the *entire* available gap
$\gamma-\gamma_0 = 0.000028337666130$ exactly, leaving zero margin. This
note (i) verifies the HZ parameters firsthand from the certificate and
reconciles a last-ulp float discrepancy in the record, (ii) independently
re-verifies the cancellation, including the kernel identity it rests on,
(iii) audits the adjacent first-cell obstruction and the trim escape, and
(iv) states exactly what is still missing for $c^*>0$: an intrinsic
realizability obstruction for the renewal profile *together with* its
saturated linear short-difference packing. No burner (e)/(a) output
realizing such an obstruction has landed in this repository as of this
writing (checked all branches; see §5).

## 1. Firsthand verification of $(a,b)$ and the 769 covering inequalities

Pinned source: `cert_m128_L6_R8.json` at erdos-30 commit
`7a6e76d582aa4eb12bc9265c8654b1faea418239`, $R=8$, $m=128$, $L=6$, $n=768$.
Definitions are those of the HZ optimization README at that commit:
$a = m\sum_r\lambda_r\sum_i(p^{(r)}_i)^2$,
$b = 1+\frac{2}{m}\sum_r\lambda_r\sum_j((w^{(r)}_j)^2-1)$, covering
inequalities $\sum_r\lambda_r\sum_i p^{(r)}_i w^{(r)}_{q+i}\ge 1$ for
$0\le q\le Lm$ (with $w_j=1$ for $j\ge Lm$).

Recomputed independently with the shipped stdlib-only checker
(`research/hou-zhao-optimize/search/check_cert.py`) and with a second,
separately written exact-`Fraction` script (`defect-constant-verify.py`):

    R=8 m=128 L=6 n=768
    min slack: q=768 value=0
    least positive slack: q=767 value=12833327035396473/6250000000000000000000000000000
    a = 258309682557403973281115232849/195312500000000000000000000000
    b = 2150863826770345232787344924316097/3200000000000000000000000000000000
    gamma^2 = 555588952317251007139929817850717808249462353352978890233870353
              /625000000000000000000000000000000000000000000000000000000000000
    gamma = 0.942837379248193
    bound = 0.9428400000  beats_bound = True

All **769** covering inequalities ($q=0,\dots,768$) hold exactly; the
minimum slack is $0$ at $q=768$ (equality) and the least positive slack is
at $q=767$. For reference the HZ baseline ($m=32$, $L=4$, $129$
inequalities) recomputes to $a=497329054138522113993707809619/
390625000000000000000000000000$, $b=69918675237166718360455326217/
100000000000000000000000000000$, $\gamma=0.942837379248193$ replaced by
$0.943492590713545$ — the two certificates must not be conflated.

### Reconciliation of the last-ulp discrepancy

PR #40 §4 prints the exact BigInt fractions

    a = 132254557469390834319930999218688 / 100000000000000000000000000000000
    b = 8603455307081380931149379697264388 / 12800000000000000000000000000000000

and the doubles $a=1.3225455746939083$, $b=0.6721449458657326$,
$\sigma=1.4027292551219064$, $\rho=1.0081871160876235$,
$\gamma=0.9428373792481931$, while an independent reconstruction gave
$b\approx0.6721449458657329$ and $\gamma\approx0.9428373792481933$.

**Resolution: the exact rationals are identical; only the float rendering
differs.** Cross-multiplication (replayed in `defect-constant-verify.py`):

- $258309682557403973281115232849 \times 512
  = 132254557469390834319930999218688$ and
  $195312500000000000000000000000 \times 512 = 10^{32}$;
- $2150863826770345232787344924316097 \times 4
  = 8603455307081380931149379697264388$ and
  $3200000000000000000000000000000000 \times 4
  = 12800000000000000000000000000000000$.

So $a$ and $b$ as fractions are the same rational numbers in both
records. Their decimal expansions are

    a = 1.32254557469390834319930999218688...
    b = 0.6721449458657328852460452888487803125...

The correctly rounded float64 values are $a=1.3225455746939083$,
$b=0.6721449458657329$, $\gamma=0.9428373792481933$,
$\sigma=\sqrt{a/b}=1.4027292551219064$, $\rho=\sqrt{2}/\sigma=
1.0081871160876235$. PR #40's printed $b=0.6721449458657326$ and
$\gamma=0.9428373792481931$ are float64 values produced by float
summation over the tables (same effect as in the shipped
`renewal-gap-replay.cjs`, which prints $b=0.6721449458657326$):
they differ from the correctly rounded doubles by $3.33\times10^{-16}$
($3$ ulps at this magnitude). The discrepancy is $10^{11}$ times smaller
than the gap scale $\gamma-\gamma_0 = 2.83\times10^{-5}$ and affects no
conclusion; the record to keep is the exact rational pair above.
(The audit note's $b\approx0.6721449458657329$ and the first-cell note's
$b\approx0.6721449458657325$ are the same phenomenon in the other
direction.)

Derived constants used below (correctly rounded float64 from the exact
rationals, unless stated otherwise):

    sigma = sqrt(a/b)        = 1.4027292551219064   (<= sqrt(2), as required)
    rho   = sqrt(2)/sigma    = 1.0081871160876235   (>= 1, as required)
    gamma = sqrt(ab)         = 0.9428373792481933
    gamma0 = 2*sqrt(2)/3     = 0.9428090415820635
    gamma - gamma0           = 0.000028337666130    (2.8337666130e-05)

## 2. The boundary weight is eight vectors, not a scalar determined by $b$

The HZ boundary weight consists of eight distinct vectors $w^{(r)}$,
$r=1,\dots,8$ (first entries $w^{(r)}_0 \approx 0.0748, 0.2455, 0.1935,
0.0154, 0.1332, 0.2509, 0.2452, 0.1520$; $\lambda$-weighted mean
$\bar w_0 \approx 0.1007$). Neither pin candidate $Q(0)=1+b\approx1.672$
nor $Q(0)=\sqrt{1+b}\approx1.293$ equals any $Q_r(0)=w^{(r)}_0$, and no
scalar function of $b$ determines the vector $Q$. The correct transfer
is $g_r = K_r * \nu_\rho$ (PR #40 §1), with $\rho=\sqrt{2b/a}$ and
$\nu_\rho$ the scaled renewal measure; the actual endpoint atom is
$\rho/2 = 0.5040935580438117$ in HZ measure units.

Two further exact endpoint numbers, re-verified here (see the audit
note for the argument they feed):

- Endpoint cover: $F(0)=\sum_r\lambda_r\sum_i p^{(r)}_i w^{(r)}_i
  = 1+\delta$ with
  $\delta = 99750079282427623252/10^{32} \approx 9.975007928242762\times10^{-13}$
  (exact; $= S_0-1$ where $S_0$ is the $q=0$ covering sum). This is a
  rationalization slack, not a robust constant: it would give a
  conditional loss of only $\sqrt2\,\delta \approx 1.411\times10^{-12}$,
  far below $\gamma-\gamma_0$.
- First-cell comparison (audit note §1): the exact inequality
  $2a(w^{(r)}_0)^2 > b\,m^2(p^{(r)}_0)^2$ holds on all $8\times128$
  cells; the minimum ratio $w_{ri}/f_{ri}$ is $\approx0.5080143601315176$
  at $(r,i)=(6,0)$.

## 3. The cancellation, independently re-verified

PR #40 §1–§3 defines, for the scaled renewal measure $\nu_\rho$ with
atom $\rho/2$ and continuous density $u(x/\rho)$,
$u(t)=(U(t)-U(t-1))/2$, $g_r=K_r*\nu_\rho$, and the per-end penalties

    E = sum_r lambda_r int_0^infty (g_r - w_r)^2,
    C = sum_r lambda_r int_0^infty g_r (w_r - 1),

with $w_r$ the left boundary step weight ($=1$ for $x\ge L$). The claim
is the exact identity

    E + 2C = b - 2*rho/3,      hence  sigma*(E + 2C) = sqrt(ab) - 2*sqrt(2)/3,

the second equality being pure algebra from $\rho^2=2b/a$:
$\sigma b=\sqrt{ab}$ and $\sigma\cdot 2\rho/3 = 2\sqrt2/3$. The
substantive content is the first identity, proved in PR #40 §3 from the
kernel identity (1): for symmetric $K$,
$\int_0^\infty(g-1)^2 = \mu_K - 2\rho/3 + (\rho^2/4)\|K\|_2^2$ with
$\mu_K=1/2$, via the renewal correlation $R(d)=d/2$ for $0<d<\rho$.

### Independent quadrature (`defect-constant-quad.py`)

Own implementation from the §1–§2 definitions (numpy float64; $U(t)$
by its inclusion–exclusion series; $g_r$ by the antiderivative form;
3-point Gauss–Legendre per breakpoint subinterval — a different rule
and segmentation from the shipped 4-point replay). One subtlety worth
recording: in the antiderivative form the $U$-difference across the
cell containing $x$ already supplies the atom term $(\rho/2)K_r(x)$;
adding it a second time inflates $J$ and $E$ by $\approx0.336$ (caught
during this verification; the shipped replay does not double-count).
Cutoff $12$; breakpoints at $i/m$ and $k\rho+i/m$:

    J = sum lambda int (g_r-1)^2   = 0.16394772887444983
    J target from (1): 1/2 - 2rho/3 + a rho^2/4
                                    = 0.1639477288744507      (diff -8.6e-16)
    E                              = 0.000015476517909609346
                                     (PR40: 0.000015476517909629217)
    C: 2 sigma C                   = 0.000006628301690628937
                                     (PR40: 0.0000066283016860653)
    E + 2C                         = 0.000020201807316974630
    b - 2 rho/3                    = 0.000020201807317321574
                                     (E+2C - (b-2rho/3) = -3.5e-16)
    sigma (E+2C)                   = 0.000028337666129856085
    gamma - gamma0                 = 0.000028337666130306970
                                     (diff -4.5e-16)

The shipped `renewal-gap-replay.cjs`, run firsthand against the local
certificate, gives the same values at every cutoff
($J=0.1639477288744474$, $E=0.000015476517909629197$,
penalty $=0.000028337666125242473$ at cutoff $12$; gap
$=0.000028337666129640837$). The renewal correlation $R(d)=d/2$ was
also checked directly by quadrature: $R(0.3),R(0.7),R(0.9)$ converge
to $d/2$ as the mesh refines ($-6.99\times10^{-4}$, $-2.24\times10^{-4}$,
$-4.34\times10^{-5}$ error at $h=1/512,1/2048,1/8192$ for $d=0.3$).

### Consequence

Conditional on a benchmark-saturating sequence and the written inverse
theorem, the limiting endpoint variance penalty $\sigma E$ and covering
penalty $2\sigma C$ sum to *exactly* the available gap
$\gamma-\gamma_0$. The three-defect bracket has no remaining slack at
the level of these limiting contributions: the direct HZ comparison
contributes a margin of **zero**, not a positive $c^*$. Any $c^*>0$ must
come from a different, additional structural inequality — see §5.

## 4. Adjacent results audited, and what they do not give

### First-cell obstruction (HZ-FIRST-CELL-INVERSE.md)

Re-verified exactly: for every row $r$ the inequality
$2a(w^{(r)}_0)^2 > b\,m^2(p^{(r)}_0)^2$ holds (exact `Fraction`
cross-products), and the HZ-native first-cell transfer forces an
endpoint mass $c_r=\sigma w^{(r)}_0/(m p^{(r)}_0)$ with

    c_r in [0.7126066049785154, 0.7126066050178161]  (all 8 rows),
    c - 1/sqrt(2) ~ 0.005499823800821924,
    2 c^2 - 1 ~ 0.015616346943249315 > 0,

against the linear microscopic budget $2c^2\le 1$. This is a written
proof candidate for strict non-attainment of the *fixed certificate's*
coefficient $\gamma$ (it does not use the Umaru inverse theorem). It
does **not** give a defect constant at the benchmark: $\gamma$ already
exceeds the registered coefficient $2\sqrt2/3$, and the argument gives
no quantitative deficit of size $\gamma-\gamma_0$. The ratio
$w^{(r)}_0/p^{(r)}_0 \approx 65.025838097$ is essentially constant
across rows, which is why all eight $c_r$ agree.

### Trim escape (RENEWAL-GAP-IDENTITY.md §5)

PR #40 §5 shows that, conditional on a benchmark-saturating sequence,
matched-cardinality trimming produces a replacement $B$ with

    holes_B(h) = o(m),   Z_B(h) = o(m),   P_B(h) = (1/2+o(1))m

for every $h=o(m^{3/2})$: the short-scale cyclic excess is seam
duplication, not a short-scale missing-class deficit, and at least
$(1/2-o(1))m$ missing cyclic classes must occur at $d>h$. The finite
combinatorial core was replayed firsthand (`trim-replay.py`):

    {'trim': 68265, 'seam': 51379}

exactly matching PR #40 §6. Consequence for this burner: the
originally framed constant — $\liminf \Delta_H(B)\ge c^*$ with
$\Delta_H$ the short-scale cyclic-defect density — is **not available
from this route as framed**: conditional on a saturating sequence, the
trimmed replacement has short-scale missing-class density $o(1)$. Any
revived constant must be stated at the scale and in the quantity where
a future obstruction actually bites, not as short-scale missing cyclic
classes. (The asymptotic estimates (i)–(iii) of §5 are PR #40's
written proofs, conditional on the profile; only the finite replay
above was re-run here.)

## 5. Status of $c^*$: OPEN — what is missing

The constant is still open. What would close it is an **intrinsic
realizability obstruction**: a structural inequality, proved for actual
Sidon sets (not from the HZ weights), showing that the boundary-renewal
profile *together with* bulk size $\approx\sqrt N$ and saturated
linear short-difference packing cannot be realized simultaneously —
with a quantitative margin. Precisely, it would suffice to prove one of
the following for every sequence realizing the profile at bulk size
$k=\sqrt N+O(N^{1/4})$:

- (a) $\liminf N^{1/4} D \ge \eta$ for some $\eta>0$ ($D$ the
  three-defect missing-difference functional), or
- (b) $\liminf \bigl[N^{1/4}V/2 - \sigma E\bigr] \ge \eta$ (variance
  strictly above its limiting endpoint value), or
- (c) $\liminf \bigl[N^{-1/4}B - 2\sigma C\bigr] \ge \eta$ (covering
  overshoot strictly above its limiting value),

since any of (a)–(c) makes the three-defect bracket exceed
$\gamma-\gamma_0$ by $\eta$, i.e. $\limsup c_N \le \gamma_0-\eta$.
That is the whole ballgame, and it must not be assumed: the endpoint
penalties alone give exactly $\gamma-\gamma_0$, and the trim escape
(§4) removes the short-scale defect version of the claim.

Two facts constrain where such an obstruction can come from:

- The two renewal profiles **can** coexist in a genuine Sidon set
  (`ENDPOINT-REALIZABILITY.md`: low-digit placement, both endpoints
  realized at the reference weight, $N^{1/4}/\sqrt2$ points per end in
  strips of width $O(N^{5/8})$, $1{,}931{,}800$ pair differences
  replayed). Those test sets have only $O(N^{5/16})$ points, not order
  $\sqrt N$. So a profile-only obstruction is refuted; the obstruction
  must use bulk size and joint short-difference saturation.
- No dedicated realizability-burner output has landed: as of this
  writing there is no branch or document in `Svyable/unsolved-math-lab`
  deriving a quantitative realizability inequality of type (a), (b) or
  (c); the next target is stated as such in PR #40 §6. (The
  full-range Frobenius gap also remains open; its current scale squeeze
  cannot be repaired by changing HZ weights.)

Until such an inequality lands, the honest statement is: **$c^*$ is
open, with the direct-comparison margin exactly zero and the
short-scale cyclic-defect version refuted as framed.** Do not force a
positive number from the numbers in §1–§3: the endpoint cover slack
$\delta\approx9.98\times10^{-13}$ (§2) is a rationalization artifact,
not a defect constant, and the first-cell overrun
$2c^2-1\approx0.0156$ (§4) is a non-attainment statement for $\gamma$,
not a benchmark deficit.

## 6. Replay

    python3 defect-constant-verify.py <path-to-cert_m128_L6_R8.json>
        # stdlib only. Exact rationals, covering count, delta, first-cell
        # inequalities, cancellation algebra. No Lean build.
    python3 defect-constant-quad.py <path-to-cert_m128_L6_R8.json>
        # numpy only. U series, g_r quadrature, E/C/J, R(d) trend.
    node renewal-gap-replay.cjs <path-to-cert_m128_L6_R8.json>
        # shipped PR #40 replay, run firsthand; see §3.
    python3 trim-replay.py
        # shipped PR #40 replay, run firsthand; see §4.

Observed outputs are recorded in §1–§4 above. The HZ baseline
recomputation (§1) uses `check_cert.py --hz-baseline
hz_baseline_data.json` from the erdos-30 repository.
