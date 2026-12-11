# Cyclic-machine particle theory — test report

Sven, Dec 11 2026: "Well test it then." Three fronts: exact derivation,
reproducible simulation (seed 20261211), live literature bounds + Bell model.

## Verdict

**Cool geometry, fake as stated physics.** One repaired kinematic variant is
exactly relativistic by construction; the literal claims (mass = cancelling
pairs, E = Nħ, Bell evaded by destruction, photon rest mass) fail exact tests
or existing bounds by enormous margins. The surviving reconstruction is the
known Feynman checkerboard / quantum walk, a different quantum theory.

## 1. What survives

Word of N steps, net displacement D (integer vector), step a, tick τ, c=a/τ.
Average velocity v = cD/N exactly (RRRRLLL → c/7 ✓). Define
E = Nε, p = (ε/c)D, mc² = ε√(N²−|D|²) (proper ticks per cycle). Then
E² = p²c² + m²c⁴, γ = N/M, v = pc²/E, Klein–Gordon dispersion — all exact.
Rest mass as internal cycling is the right shape; zitterbewegung/checkerboard
is its known quantum form.

## 2. Exact kills

- **Dimensions:** E = Nħ inconsistent (ħ is action). Repair ε = ħc/a forces
  energy quantization and a scale dilemma: Planck a ⇒ Planck-mass lightest
  particle; electron-mass LR ⇒ no photons below m_ec²/2. Both excluded.
- **Literal mass:** mc² = (cancelling pairs)ε gives dispersion defect
  (2P‖D‖₁+‖D‖₁²−|D|²)ε² ≥ 0, zero only at rest/lightlike. RU, RRU have zero
  cancelling pairs yet are timelike: direction change, not cancellation,
  makes mass. Simulation: RMS residual 0.28–0.82 at N=32; exact only 0.36%.
- **Anisotropy (decisive):** massless needs all steps identical ⇒ light at c
  only along 6 lattice axes. Speed cap by direction: axis 1.000c, face
  diagonal 0.707c, body diagonal 0.577c, at every N. Cavity Michelson–Morley
  bounds Δc/c ~ 10⁻¹⁸ (Nagel+2015); GW170817 photon–GW speed ~10⁻¹⁵.
  Predicted anisotropy ~10⁻¹ is excluded by ~17 orders of magnitude.
- **de Broglie:** spatial repeat λ grows with p (λp = t² in simulation),
  opposite λ = h/p. E ≠ h/T (ratio N²/2π); cycle-frequency reading inverts
  N-dependence. Repaired λ = 2πa/|D| is imposed, not the machine's repeat.
- **Uncertainty:** absent. Deterministic word+phase = exact x and p.
- **Species:** fixed mass needs N²−|D|² = M₀² Diophantine; sparse velocities
  (M₀=2: rest, γ=3/2, nothing at v=c/2); some words have no rest frame.
  Lorentz invariance only asymptotic, preferred lattice frame remains.

## 3. Simulation numbers

Random lists = random walks, RMS v/c = 1/√N; bulk isotropy statistical
(~10⁻³) but exact speed shells anisotropic (ΣD̂⁴ = 1 axis shell, 1/3 body
diagonal at N=16). Square loops FFT fundamental power 0.97–0.98 — periodic
by construction, not emergent. Speed quantization gaps near 0.5c:
0.0050 (N=20) → 0.00020 (N=100); gap below c stays coarse; non-axis cap
never densifies away. Order matters beyond D (internal deviation 0.707
alternating vs 8.485 blocked, same v).

## 4. Bounds vs predictions

- Photon mass PDG 2024: m_γ < 10⁻¹⁸ eV/c² ⇒ 1−v/c < 5×10⁻³⁷ at 1 eV.
  Diagonal-photon deficit 0.29–0.42 excluded outright.
- Dispersion: Fermi/LHAASO GRB linear LIV scale > 10 E_Pl; O(1) linear
  Planck term excluded, purely quadratic Planck lattice survives — but
  anisotropy above is O(1), not Planck-suppressed, so no rescue.
- Bell: local bound |S| ≤ 2, QM 2√2, loophole-free violations to p < 10⁻¹⁰⁸
  (Storz 2023). Explicit machine model (list+phase hidden state, destroyed
  after output): S = ±2 exact, MC −2.008. **Destruction does not evade
  Bell** — Bell assumes local factorisation, measurement independence,
  complete accounting; not survival. S > 2 needs a named loophole:
  postselection (detection, closed), measurement dependence (must be in
  initial conditions, destruction at spacelike-separated measurement can't
  create it), or nonlocal rewrite (concedes nonlocality + preferred
  foliation, owes no-signalling).

## 5. Distinguishing experiment / obstruction

Already performed by existing experiments: rotate a cavity / compare light
speed axis vs diagonal. Theory as stated predicts up to 42% deficit;
bound is 10⁻¹⁸. No new experiment needed. To revive, theory owes: (a,τ)
values, mechanism cancelling anisotropic + linear dispersion terms,
transverse-fraction scaling for photon mass, declared Bell loophole with
quantitative prediction, emergent Lorentz + no-signalling. Checkerboard/
quantum-walk reconstruction (sum over words, reversal amplitudes) is the
known route where mass = reversal rate — cool, real, and not this claim.

Files: derivation.md, simulation.md, simulate.py, results.json/txt,
bounds-bell.md, bell.py. Labels: exact algebra / reproducible simulation /
live-cited bounds; no claim beyond those.
