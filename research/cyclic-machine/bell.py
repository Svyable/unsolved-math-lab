#!/usr/bin/env python3
"""
Explicit cyclic-machine Bell models.

Hidden state lambda = (instruction list, phase) carried by each wing,
plus any shared seed from the common past.  A local measurement is a
(possibly stochastic) function of the local setting and lambda only.
'Destruction' = after producing its output, a wing's list/phase is
erased/replaced.  We enumerate / compute CHSH
    S = E00 + E01 + E10 - E11,   E_xy = <A_x B_y>
for: (1) all deterministic local strategies, (2) a concrete cyclic
phase machine, (3) destruction-after-output, (4) postselection
(detection loophole), (5) measurement dependence, (6) nonlocal rewrite.
"""
import itertools, math, random
from fractions import Fraction

def S_of(E): return E[0][0] + E[0][1] + E[1][0] - E[1][1]

# ---- 1. All deterministic local strategies: A0,A1,B0,B1 in {+1,-1} ----
vals = set()
for A0, A1, B0, B1 in itertools.product([1, -1], repeat=4):
    E = [[A0*B0, A0*B1], [A1*B0, A1*B1]]
    vals.add(S_of(E))
print("1. deterministic local strategies: attainable S =", sorted(vals),
      " max =", max(vals))
# Stochastic local: a_x=<A_x|lam>, b_y=<B_y|lam> in [-1,1];
# S(lam)=a0(b0+b1)+a1(b0-b1) <= |b0+b1|+|b0-b1| = 2 max(|b0|,|b1|) <= 2.
mx = max(abs(a0*(b0+b1)+a1*(b0-b1))
         for a0 in [i/20 for i in range(-20,21)]
         for a1 in [i/20 for i in range(-20,21)]
         for b0 in [i/20 for i in range(-20,21)]
         for b1 in [i/20 for i in range(-20,21)])
print("   stochastic local (grid a_x,b_y in [-1,1]): max |S(lam)| =", mx)

# ---- 2. Concrete cyclic machine -------------------------------------
# Shared phase phi = 2*pi*k/N (position in a cyclic instruction list,
# e.g. a repeating L/R/U/D... pattern encoding a direction).  Wing B
# carries the opposite list (phi+pi).  Setting = analyser angle.
# Output = sign of projection of the machine's direction on analyser.
# After output the list is destroyed/replaced at random: irrelevant to
# this trial's already-produced pair (A,B).
def cyclic_S(N, angs_a=(0.0, math.pi/2), angs_b=(math.pi/4, -math.pi/4)):
    E = [[0.0]*2 for _ in range(2)]
    for k in range(N):
        phi = 2*math.pi*k/N + 0.123  # offset avoids sign(0) ties
        for x in range(2):
            A = 1 if math.cos(phi-angs_a[x]) >= 0 else -1
            for y in range(2):
                B = 1 if math.cos(phi+math.pi-angs_b[y]) >= 0 else -1
                E[x][y] += A*B/N
    return E, S_of(E)
for N in (8, 64, 4096):
    E, s = cyclic_S(N)
    print(f"2. cyclic phase machine N={N}: E={[[round(v,4) for v in r] for r in E]} S={s:.4f}")
# Monte Carlo with destruction + random replacement, settings indep. of lambda
rng = random.Random(1); tot = [[0]*2 for _ in range(2)]; cnt = [[0]*2 for _ in range(2)]
angs_a=(0.0, math.pi/2); angs_b=(math.pi/4,-math.pi/4)
for _ in range(400_000):
    phi = rng.uniform(0, 2*math.pi); x = rng.randrange(2); y = rng.randrange(2)
    A = 1 if math.cos(phi-angs_a[x]) >= 0 else -1
    B = 1 if math.cos(phi+math.pi-angs_b[y]) >= 0 else -1
    phi = rng.uniform(0, 2*math.pi)  # destruction/replacement AFTER output
    tot[x][y] += A*B; cnt[x][y] += 1
E = [[tot[x][y]/cnt[x][y] for y in range(2)] for x in range(2)]
print(f"   MC + destruction-after-output: S={S_of(E):.4f}  (QM singlet: {2*math.sqrt(2):.4f})")

# ---- 3. Postselection / detection loophole --------------------------
# lambda=(x*,y*) uniform on {0,1}^2, independent of settings.
# Alice 'clicks' (survives interaction) iff x=x*; Bob iff y=y*.
# Outputs A=+1; B=+1 except B=-1 when lambda=(1,1) (on retained trials
# lambda reveals the actual setting pair to each wing locally).
# Retained (coincidence) trials: S_cond = 4.  Counting ALL trials
# (no-click -> 0, or -> +1) restores S<=2.
for fill in (0, 1):
    E = [[Fraction(0)]*2 for _ in range(2)]; Ec = [[Fraction(0)]*2 for _ in range(2)]
    for xs, ys in itertools.product([0,1], repeat=2):
        for x, y in itertools.product([0,1], repeat=2):
            A = 1 if x == xs else fill
            B = (-1 if (xs,ys)==(1,1) else 1) if y == ys else fill
            E[x][y] += Fraction(A*B, 4)
            if x == xs and y == ys: Ec[x][y] = Fraction(A*B)  # only lam=(x,y) retained
    print(f"3. postselection fill={fill}: S_all={float(S_of(E)):.3f}  "
          f"S_retained-only={float(S_of(Ec)):.3f}  "
          f"(each wing clicks 1/2, coincidences 1/4 of trials)")

# ---- 4. Measurement dependence --------------------------------------
# With prob. q, lambda is tailored to the settings (rho(lam|x,y)!=rho(lam));
# else an optimal local strategy with S=2.  Crude mixture: S=2+2q.
for target, name in [(2.42,"Hensen 2015"), (2*math.sqrt(2),"QM 2sqrt2"), (4,"PR box")]:
    print(f"4. measurement-dependence mixture to reach S={target:.4f} ({name}): q={(target-2)/2:.4f}")
print("   (Hall's optimal model needs only ~14% freedom-of-choice loss for")
print("    full singlet correlations; this mixture is illustrative, not optimal.)")

# ---- 5. Nonlocal destruction/rewrite --------------------------------
# Alice's interaction instantly rewrites Bob's list using x (spacelike):
# B := A if (x,y)!=(1,1) else -A  => PR-box correlations, S=4, no-signalling
# marginals if A is a fair coin.  This is nonlocality, not local destruction.
E = [[1,1],[1,-1]]; print("5. nonlocal rewrite (PR box): S =", S_of(E),
      " QM caps at 2sqrt2 =", round(2*math.sqrt(2),4))

# ---- 6. Bound conversions -------------------------------------------
hbarc = 1.973269804e-7  # eV*m
print(f"6. m_gamma<1e-18 eV/c^2 => Compton wavelength > {hbarc/1e-18:.3e} m"
      f" = {hbarc/1e-18/1.496e11:.2f} AU; 1-v/c ~ m^2c^4/(2E^2) <"
      f" {0.5*(1e-18/1)**2:.1e} at E=1 eV, {0.5*(1e-18/31e9)**2:.1e} at 31 GeV")
Epl = 1.22e19  # GeV
print(f"   Vasileiou13: E_QG1>7.6 Epl={7.6*Epl:.2e} GeV, E_QG2>1.3e11 GeV")
print(f"   LHAASO24:    E_QG1>10 Epl={10*Epl:.2e} GeV, E_QG2>6e-8 Epl={6e-8*Epl:.2e} GeV")
print(f"   quadratic lattice spacing a<hbar*c/E_QG2 = {1.973e-16/(6e-8*Epl):.2e} m"
      f" ({1.973e-16/(6e-8*Epl)/1.616e-35:.1e} Planck lengths, O(1) coeff. ignored)")
