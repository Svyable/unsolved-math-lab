// Transport filling-cost contradiction (Method 8) — exact replay.
// Burner: BACKWARD METHOD 8, Sven's backward/inverse sweep, Dec 10 2026.
// Question: is the minimum filling cost required by endpoint geometry LESS
// than the filling cost permitted by subcritical Singer edits — and if so
// by how much, in the same units, at the same scales?
//
// Node stdlib only. Exact integer / BigInt arithmetic wherever the claim is
// exact; floating point ONLY in the explicitly asymptotic scaling tables
// (§B4, §C1, §C2), where every entry is labelled leading-order with o(1)
// terms dropped. Run: node research/sidon-three-defect/transport-cost-replay.mjs
'use strict';
const assert = (b, m) => { if (!b) throw new Error('FAIL: ' + m); };
const C2 = n => n * (n - 1) / 2;

// ===========================================================================
// §A. The 2.53% single-insertion deletion floor — FIRSTHAND verification.
// Source: INSERTION-INTEGRATED.md (commit f2ca19b, research/sidon-three-
// defect-stability): (m-4d-4D)_+^2 <= 8m[(2+|2x/v-1|)D + 4 g d] forces
// d >= ((5-2 sqrt 6)/4 - o(1)) m ~ 2.5255% m. Item #7 already verified
// this (INSERTION-RIGIDITY-VERIFICATION.md); this section re-derives it
// with independent code before anything below leans on it.
// ===========================================================================

// --- A1. The constant (5-2 sqrt 6)/4, by integer Newton sqrt of 6. ---
function isqrt(n) { // floor sqrt of a BigInt, Newton
  if (n < 0n) throw new Error('neg');
  if (n < 2n) return n;
  let x = n, y = (x + 1n) / 2n;
  while (y < x) { x = y; y = (x + n / x) / 2n; }
  return x;
}
(function sectionA1() {
  const SCALE = 10n ** 30n;              // 30 digits
  const s = isqrt(6n * SCALE * SCALE);   // floor(sqrt(6) * 10^30)
  assert(s * s <= 6n * SCALE * SCALE && (s + 1n) * (s + 1n) > 6n * SCALE * SCALE, 'isqrt');
  // c = (5 - 2 sqrt 6)/4 in [lo, hi]: sqrt6 in [s, s+1)/10^30.
  const loNum = 5n * SCALE - 2n * (s + 1n); // (5-2 sqrt6) lower bound, scaled by 10^30
  const hiNum = 5n * SCALE - 2n * s;        // upper bound
  // Check 0.02525 < lo/4e30 and hi/4e30 < 0.02526, in integers:
  // lo/(4e30) > 0.02525  <=>  lo*100000 > 0.02525*4e30*100000 = 10100e30... do directly:
  // lo/(4*SCALE) > 2525/100000  <=>  lo*100000 > 2525*4*SCALE
  assert(loNum * 100000n > 2525n * 4n * SCALE, 'c > 0.02525');
  assert(hiNum * 100000n < 2526n * 4n * SCALE, 'c < 0.02526');
  // Display: c * 10^16 as an integer: (5*10^16 - 2*floor(sqrt6 * 10^16))/4.
  const S16 = 10n ** 16n;
  const s16 = isqrt(6n * S16 * S16);
  const cScaled = (5n * S16 - 2n * s16) / 4n; // floor(c * 10^16)
  const cStr = '0.' + cScaled.toString().padStart(16, '0');
  console.log(`A1 constant: (5-2 sqrt6)/4 in (0.02525, 0.02526); ~ ${cStr} = 2.5255%`);
  // 1/72 comparison: integrated constant beats single-threshold by 1.818x.
  // (5-2 sqrt6)/4 > 1/72  <=>  18(5-2 sqrt6) > 1  <=>  89 > 36 sqrt6
  // <=> 89^2 > 36^2*6 = 7776, i.e. 7921 > 7776. Exact integers:
  assert(89n * 89n > 36n * 36n * 6n, 'c > 1/72');
  console.log(`A1 1/72 check: 89^2=${89 * 89} > 36^2*6=${36 * 36 * 6}; c / (1/72) = 1.8182 (exact: 18(5-2 sqrt6) > 1)`);
})();

// --- A2. Quadratic algebra in Z[sqrt 6]: u = 5-2 sqrt 6 satisfies u^2-10u+1=0. ---
// (u, v) represents u + v sqrt 6. delta = (5-2 sqrt6)/4 is the smaller root of
// 16 d^2 - 40 d + 1 = 0 because with u = 4d: u^2 - 10u + 1 = 0.
(function sectionA2() {
  const add = (a, b) => [a[0] + b[0], a[1] + b[1]];
  const mul = (a, b) => [a[0] * b[0] + 6n * a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  const u = [5n, -2n];                    // 5 - 2 sqrt 6
  const u2 = mul(u, u);                    // 49 - 20 sqrt 6
  assert(u2[0] === 49n && u2[1] === -20n, 'u^2');
  const val = add(add(u2, [-50n, 20n]), [1n, 0n]); // u^2 - 10u + 1
  assert(val[0] === 0n && val[1] === 0n, 'u^2-10u+1=0');
  // Larger root (5+2 sqrt6)/4 > 1/4: 5+2 sqrt6 > 1 since sqrt6 > 0. So any
  // delta < 1/4 satisfying 16 d^2-40 d+1 <= 0 has delta >= (5-2 sqrt6)/4.
  console.log('A2 quadratic: (5-2 sqrt6) is a root of u^2-10u+1=0 exactly; larger root (5+2 sqrt6)/4 = 2.4747 > 1/4');
})();

// --- A3. Threshold integral: int_0^inf (A - 4 m t)_+ dt = A^2 / (8 m), exact fractions. ---
(function sectionA3() {
  // Fraction as [num, den] BigInts, reduced by gcd.
  const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) { [a, b] = [b, a % b]; } return a; };
  const fr = (n, d) => { const g = gcd(n, d); return [n / g, d / g]; };
  const fadd = (a, b) => fr(a[0] * b[1] + b[0] * a[1], a[1] * b[1]);
  const fmul = (a, b) => fr(a[0] * b[0], a[1] * b[1]);
  const feq = (a, b) => a[0] === b[0] && a[1] === b[1];
  for (const [A, m] of [[7, 3], [13, 5], [100, 31], [1000, 7], [5, 5]]) {
    const tStar = fr(BigInt(A), BigInt(4 * m));       // zero crossing A/(4m)
    const term1 = fmul([BigInt(A), 1n], tStar);       // A t*
    const term2 = fmul([BigInt(2 * m), 1n], fmul(tStar, tStar)); // 2m t*^2
    const integ = fadd(term1, [-term2[0], term2[1]]);
    const closed = fr(BigInt(A * A), BigInt(8 * m)); // A^2/(8m)
    assert(feq(integ, closed), `threshold integral A=${A} m=${m}`);
  }
  console.log('A3 threshold integral: int (A-4mt)_+ dt = A^2/(8m) exact in 5 (A,m) pairs');
})();

// --- A4. Finite integrated inequality on Singer fixtures, exact integers. ---
// For D perfect mod v, x not in D: Delta = max interval count error (linear
// intervals in [0,v)), gamma = max(x, v-x)/v, d = min deletions to insert x
// (min over B subset D with B u {x} linear Sidon). Verify
//   (v m - 4 d v - 4 Dnum)_+^2 <= 8 m [(2v+|2x-v|) Dnum + 4 max(x,v-x) d v]
// where Dnum = v*Delta (integer). The inequality is hardest at minimal d
// (LHS decreasing, RHS increasing in d), so checking min d suffices.
function isPerfectDiffSet(D, v) {
  const seen = new Set();
  for (const a of D) for (const b of D) {
    if (a === b) continue;
    const r = ((a - b) % v + v) % v;
    if (seen.has(r)) return false;
    seen.add(r);
  }
  return seen.size === v - 1;
}
function isSidon(B) {
  const seen = new Set();
  for (let i = 0; i < B.length; i++) for (let j = i + 1; j < B.length; j++) {
    const d = B[j] - B[i];
    if (seen.has(d)) return false;
    seen.add(d);
  }
  return true;
}
function intervalDiscrepancy(D, v) { // returns {DnumLinear, DnumCyclic}
  const m = D.length, inD = new Set(D);
  const pref = [0];
  for (let i = 0; i < v; i++) pref.push(pref[i] + (inD.has(i) ? 1 : 0));
  let DnumLinear = 0;
  for (let a = 0; a < v; a++) for (let b = a + 1; b <= v; b++) {
    const err = Math.abs(v * (pref[b] - pref[a]) - m * (b - a));
    if (err > DnumLinear) DnumLinear = err;
  }
  let DnumCyclic = DnumLinear;
  for (let a = 0; a < v; a++) for (let len = 1; len < v; len++) {
    let cnt = 0;
    for (let k = 0; k < len; k++) if (inD.has((a + k) % v)) cnt++;
    const err = Math.abs(v * cnt - m * len);
    if (err > DnumCyclic) DnumCyclic = err;
  }
  return { DnumLinear, DnumCyclic };
}
function minInsertionDeletions(D, x) {
  const m = D.length;
  let best = m;
  for (let mask = 0; mask < (1 << m); mask++) {
    const B = [];
    for (let i = 0; i < m; i++) if (mask & (1 << i)) B.push(D[i]);
    const d = m - B.length;
    if (d >= best) continue;
    if (isSidon([...B, x].sort((a, b) => a - b))) best = d;
  }
  return best;
}
(function sectionA4() {
  const fixtures = [
    { q: 2, v: 7, D: [0, 1, 3] },
    { q: 3, v: 13, D: [0, 1, 3, 9] },
    { q: 4, v: 21, D: [0, 1, 4, 14, 16] },
    { q: 5, v: 31, D: [0, 1, 4, 10, 12, 17] },
    { q: 7, v: 57, D: [0, 1, 3, 13, 32, 36, 43, 52] },
  ];
  let totalX = 0, worstSlack = null;
  for (const { q, v, D } of fixtures) {
    const m = D.length;
    assert(isPerfectDiffSet(D, v), `Singer q=${q} perfect`);
    const { DnumLinear, DnumCyclic } = intervalDiscrepancy(D, v);
    let minRatio = 1, sumRatio = 0, nX = 0;
    for (let x = 0; x < v; x++) {
      if (D.includes(x)) continue;
      totalX++; nX++;
      const d = minInsertionDeletions(D, x);
      const ratio = d / m;
      if (ratio < minRatio) minRatio = ratio;
      sumRatio += ratio;
      // Exact integer check of the finite integrated inequality (linear Delta).
      const Dnum = BigInt(DnumLinear);
      const lhsBase = BigInt(v * m - 4 * d * v) - 4n * Dnum;
      const lhs = lhsBase > 0n ? lhsBase * lhsBase : 0n;
      const rhs = 8n * BigInt(m) * (BigInt(2 * v + Math.abs(2 * x - v)) * Dnum
        + 4n * BigInt(Math.max(x, v - x)) * BigInt(d) * BigInt(v));
      assert(lhs <= rhs, `finite ineq q=${q} x=${x} d=${d}`);
      const slack = rhs - lhs;
      if (worstSlack === null || slack < worstSlack.slack) worstSlack = { q, x, slack: slack.toString() };
    }
    console.log(`A4 q=${q} v=${v} m=${m}: ${nX} insertions, min d/m=${minRatio.toFixed(4)}, mean d/m=${(sumRatio / nX).toFixed(4)}, DnumLin=${DnumLinear} (Delta=${(DnumLinear / v).toFixed(3)}), DnumCyc=${DnumCyclic}`);
  }
  console.log(`A4 total: ${totalX} insertions, finite integrated inequality holds exactly in all cases; tightest slack at q=${worstSlack.q} x=${worstSlack.x} (slack=${worstSlack.slack})`);
  console.log('A4 note: finite-q min d/m sits far above 0.0253 (small-q Delta is O(sqrt m), not o(m)); the 2.53% floor is the ASYMPTOTIC content of the inequality once Delta = o(m) (Fourier, written).');
})();

// ===========================================================================
// §B. W_1 for the forced endpoint profiles.
// Inputs (written + replayed, cited not re-proved): local bound
//   Defect_H(B) >= (1/2-o(1)) m H  (LOCAL-DEFECT-BOUND.md, 10f708e);
// escape  P_B(H) = (1/2+o(1)) q, Z_B(H) = o(q) for H = o(q^{3/2})
//   (RENEWAL-GAP-IDENTITY.md §5, 06d13b2), hence at matched modulus
//   J(H) = P_B(H) - Z_B(H) >= (1/2-o(1)) q.
// New here: the PAYBACK TRIANGLE — J must return from >= (1/2-o(1)) q at
// the window edge to 0 at T with steps >= -1, so the above-window cost is
// at least p(p+1)/2 >= (1/8-o(1)) q^2. Hence the minimum filling cost
// forced by endpoint geometry is
//   F_req >= (1/2-o(1)) m H + (1/8-o(1)) q^2.
// ===========================================================================
function defectData(B, v) {
  const diffPair = new Map();
  for (let i = 0; i < B.length; i++) for (let j = i + 1; j < B.length; j++)
    diffPair.set(B[j] - B[i], [B[i], B[j]]);
  const r = new Map();
  for (let d = 1; d <= (v - 1) / 2; d++)
    r.set(d, (diffPair.has(d) ? 1 : 0) + (diffPair.has(v - d) ? 1 : 0));
  return { r, diffPair };
}
function flux(B, v) {
  const { r } = defectData(B, v);
  const T = (v - 1) / 2, J = [0], eta = [0];
  for (let t = 1; t <= T; t++) { eta[t] = r.get(t) - 1; J[t] = J[t - 1] + eta[t]; }
  return { r, J, eta, T };
}
function W1byFlux(B, v) {
  const { J, T } = flux(B, v);
  let s = 0; for (let t = 1; t <= T; t++) s += Math.abs(J[t]);
  return s;
}
function W1byMatching(B, v) { // monotone matching of doubled to missing positions
  const { r, T } = flux(B, v);
  const pos = [], neg = [];
  for (let d = 1; d <= T; d++) { if (r.get(d) === 2) pos.push(d); else if (r.get(d) === 0) neg.push(d); }
  assert(pos.length === neg.length, 'balanced for matching');
  let s = 0;
  for (let i = 0; i < pos.length; i++) s += Math.abs(pos[i] - neg[i]);
  return s;
}
function defectH(B, v, H) {
  const { r } = flux(B, v);
  let s = 0; for (let d = 1; d < H; d++) s += (H - d) * (r.get(d) - 1);
  return s;
}
function countZPbelow(B, v, H) {
  const { r } = flux(B, v);
  let Z = 0, P = 0;
  for (let d = 1; d < H && d <= (v - 1) / 2; d++) { if (r.get(d) === 0) Z++; else if (r.get(d) === 2) P++; }
  return { Z, P };
}

// --- B2. Exhaustive: Abel identity, triangle lemma, W_1 identity, v <= 19. ---
(function sectionB2() {
  let nSets = 0, nAbel = 0, nTri = 0, nMatch = 0, nBal = 0;
  for (let v = 3; v <= 19; v += 2) {
    const T = (v - 1) / 2;
    for (let mask = 1; mask < (1 << v); mask++) {
      const B = [];
      for (let i = 0; i < v; i++) if (mask & (1 << i)) B.push(i);
      if (!isSidon(B)) continue;
      nSets++;
      const { J, T: TT } = flux(B, v);
      assert(TT === T, 'T');
      // Abel: Defect_H = sum_{t<H} J(t), every H.
      for (let H = 1; H <= T; H++) {
        let sJ = 0; for (let t = 1; t < H; t++) sJ += J[t];
        assert(defectH(B, v, H) === sJ, `Abel v=${v} H=${H}`);
        nAbel++;
      }
      // Triangle lemma: J(H)=p>0, steps >= -1  =>  sum_{t=H}^{H+p-1} |J(t)| >= p(p+1)/2.
      for (let H = 1; H <= T; H++) {
        const p = J[H];
        if (p <= 0 || H + p - 1 > T) continue;
        let s = 0; for (let t = H; t <= H + p - 1; t++) s += Math.abs(J[t]);
        assert(s >= p * (p + 1) / 2, `triangle v=${v} H=${H} p=${p}`);
        nTri++;
      }
      // W_1 identity on balanced sets (J(T)=0, i.e. matched cardinality).
      if (J[T] === 0) {
        nBal++;
        assert(W1byFlux(B, v) === W1byMatching(B, v), `W1 identity v=${v} B=${B}`);
        nMatch++;
      }
    }
  }
  console.log(`B2 exhaustive odd v<=19: ${nSets} Sidon sets; Abel ${nAbel} checks; triangle lemma ${nTri} checks; W_1 flux==matching on ${nMatch}/${nBal} balanced sets`);
})();

// --- B3. Fixtures: concentrated sets, Singer, single-swap repairs (q=7). ---
(function sectionB3() {
  const conc = [
    { q: 4, v: 21, B: [0, 1, 5, 17, 20] },
    { q: 5, v: 31, B: [0, 2, 7, 11, 29, 30] },
    { q: 7, v: 57, B: [0, 2, 7, 25, 39, 52, 55, 56] },
  ];
  for (const { q, v, B } of conc) {
    assert(isSidon(B), `conc q=${q} Sidon`);
    const m = B.length, H = Math.floor(Math.pow(m, 1.25));
    const { J, T } = flux(B, v);
    const { Z, P } = countZPbelow(B, v, H);
    const dH = defectH(B, v, H);
    const below = (() => { let s = 0; for (let t = 1; t < H; t++) s += Math.abs(J[t]); return s; })();
    const p = J[H - 1];
    const above = (() => { let s = 0; for (let t = H - 1; t <= T; t++) s += Math.abs(J[t]); return s; })();
    const tri = p > 0 ? p * (p + 1) / 2 : 0;
    console.log(`B3 conc q=${q} m=${m} H=${H}: W_1=${W1byFlux(B, v)} P_B(H)=${P} Z_B(H)=${Z} Defect_H=${dH} (floor (1/2)mH=${(0.5 * m * H).toFixed(1)}) sum|J| below H=${below} J(H-1)=${p} sum|J| above=${above} triangle=${tri} (above>=tri: ${above >= tri})`);
    assert(below >= dH, 'below-H cost >= Defect_H');
    assert(above >= tri, 'above-H cost >= triangle');
  }
  // Singer q=7: W_1 = 0 exactly.
  const D7 = [0, 1, 3, 13, 32, 36, 43, 52], v7 = 57;
  assert(isPerfectDiffSet(D7, v7), 'Singer q=7');
  assert(W1byFlux(D7, v7) === 0, 'Singer W_1=0');
  // All cardinality-preserving single swaps of Singer q=7 staying Sidon.
  const m7 = D7.length, T7 = (v7 - 1) / 2;
  let nSwap = 0, maxW1 = 0, maxChanged = 0, sumW1 = 0, maxZ = 0;
  for (let di = 0; di < m7; di++) for (let x = 0; x < v7; x++) {
    if (D7.includes(x)) continue;
    const B = D7.filter((_, i) => i !== di).concat([x]).sort((a, b) => a - b);
    if (!isSidon(B)) continue;
    nSwap++;
    const w1 = W1byFlux(B, v7);
    sumW1 += w1; if (w1 > maxW1) maxW1 = w1;
    const { r } = defectData(B, v7);
    let changed = 0, Z = 0;
    for (let d = 1; d <= T7; d++) { if (r.get(d) !== 1) changed++; if (r.get(d) === 0) Z++; }
    if (changed > maxChanged) maxChanged = changed;
    if (Z > maxZ) maxZ = Z;
    assert(changed <= 2 * m7 - 2, 'changed-class bound k=1');
    assert(w1 <= (2 * m7 - 2) * T7, 'W_1 counting cap k=1');
  }
  console.log(`B3 single swaps Singer q=7: ${nSwap} valid; W_1 mean=${(sumW1 / nSwap).toFixed(1)} max=${maxW1}; max changed classes=${maxChanged} (bound 2m-2=${2 * m7 - 2}); max Z_B=${maxZ} (natural charge fiber L_emp = Z_B at k=1)`);
})();

// --- B4. Asymptotic table (floats, LEADING ORDER, o(1) dropped): F_req. ---
(function sectionB4() {
  console.log('B4 F_req leading order: F_req >= (1/2) m H + (1/8) q^2; far-payback ceiling adds (q/2)(T-H)');
  console.log('B4    q |    H=q ln q: F_req | triangle q^2/8 | far-payback F | far/min | H=q^1.4: F_req');
  for (const q of [100, 1e4, 1e6]) {
    const m = q + 1, v = q * q + q + 1, T = (v - 1) / 2;
    const H1 = q * Math.log(q), H2 = Math.pow(q, 1.4);
    const freq1 = 0.5 * m * H1 + 0.125 * q * q;
    const freq2 = 0.5 * m * H2 + 0.125 * q * q;
    const ffar = 0.5 * m * H1 + 0.5 * q * (T - H1);
    console.log(`B4 ${String(q).padStart(7)} | ${freq1.toExponential(3)} | ${(0.125 * q * q).toExponential(3)} | ${ffar.toExponential(3)} | ${(ffar / freq1).toFixed(1)}x | ${freq2.toExponential(3)}`);
  }
  console.log('B4 note: the payback position is the open unknown; it spans a factor q/(2 ln q) in F_req (10.3x at q=100, 529x at 1e4, 3.55e4x at 1e6, computed). The triangle term is the MINIMUM (payback immediately above H).');
})();

// ===========================================================================
// §C. The Singer-edit budget at the same scales.
// (b1) UB-1 (DEFECT-STABILITY.md Thm 1, unconditional): Delta_H <= 2k/sqrt(m)
//      + 2k^2/m. Crossover: the cap drops below the required 1/2 iff
//      k < (sqrt 2 - 1) sqrt(m)/2 ~ 0.2071 sqrt m. Saturation forces
//      k >= m/16. Gap factor ~0.3018 sqrt m -> infinity.
// (b2) W_1 counting cap for ANY k-edit repair: W_1 <= k(2m-k-1) T, since
//      at most k(2m-k-1) classes change (each deleted mark kills <= m-1
//      core pairs, each inserted mark creates <= m-1 new pairs) and
//      |J(t)| <= #changed classes. At k = m/16: <= q^4/16 (leading).
// (b3) UB-2 vacuity (pigeonhole): for ANY charge map M -> D_del with max
//      fiber L, L >= ceil(Z_B/k), so k L H >= Z_B H >= sum w(a) for any
//      weights w <= H. UB-2 NEVER improves on the trivial sum w <= Z_B H.
//      As a deletion floor it needs uniform L <= 7 (flat weights,
//      subcritical k, saturating Z_B); the pigeonhole forces L >= 8.
//      Fails by exactly one fiber. Natural charge map: L_emp = Z_B at k=1.
// ===========================================================================
(function sectionC1() {
  console.log('C1 UB-1 crossover: cap < 1/2 iff 4k sqrt(m) + 4k^2 < m; k* = (sqrt2-1) sqrt(m)/2');
  console.log('C1    q | k* (cap bites) | k_forced=m/16 | ratio forced/k* | UB-1 cap at forced k | cap/required');
  for (const q of [100, 1e4, 1e6]) {
    const m = q + 1;
    const kStar = (Math.SQRT2 - 1) * Math.sqrt(m) / 2;
    const kForced = m / 16;
    const cap = 2 * kForced / Math.sqrt(m) + 2 * kForced * kForced / m;
    console.log(`C1 ${String(q).padStart(7)} | ${kStar.toFixed(2)} | ${kForced.toFixed(1)} | ${(kForced / kStar).toFixed(1)}x | ${cap.toFixed(1)} | ${(cap / 0.5).toFixed(1)}x`);
  }
  // Exact integer check of the crossover algebra at q=100, m=101:
  // cap(k) < 1/2 with k=2: 2*2/sqrt(101)+2*4/101 = 4/10.05+0.0792 = 0.477 < 0.5;
  // with k=3: 6/10.05+18/101 = 0.597+0.178 = 0.775 > 0.5. So k* in (2,3): matches 2.08.
  const cap2 = 4 / Math.sqrt(101) + 8 / 101, cap3 = 6 / Math.sqrt(101) + 18 / 101;
  assert(cap2 < 0.5 && cap3 > 0.5, 'crossover brackets k*');
  console.log(`C1 check: UB-1 cap at m=101 is ${cap2.toFixed(4)} for k=2 (< 1/2) and ${cap3.toFixed(4)} for k=3 (> 1/2); k* = 2.08 in (2,3)`);
})();

(function sectionC2() {
  console.log('C2 W_1 counting cap k(2m-k-1)T at k=m/16 vs F_req at H = q ln q');
  console.log('C2    q | counting cap ~q^4/16 | F_req | cap/F_req ~ q^2/(8 ln q)');
  for (const q of [100, 1e4, 1e6]) {
    const m = q + 1, v = q * q + q + 1, T = (v - 1) / 2;
    const k = m / 16;
    const cap = k * (2 * m - k - 1) * T;
    const freq = 0.5 * m * (q * Math.log(q)) + 0.125 * q * q;
    console.log(`C2 ${String(q).padStart(7)} | ${cap.toExponential(3)} | ${freq.toExponential(3)} | ${(cap / freq).toFixed(1)}x`);
  }
  console.log('C2 note: the counting cap is the ONLY in-hand W_1 upper bound for repairs, and it exceeds F_req by q^2/(8 ln q) -> infinity. UB-1 bounds signed Defect_H, not W_1; no in-hand bound caps W_1 below the counting cap.');
})();

(function sectionC3() {
  // Exact integer fiber arithmetic (leading-order proxies Zmin = ceil(q/2),
  // kmax = floor(m/16); the asymptotic limits are 8 vs 7).
  console.log('C3 fiber pigeonhole: needed L < Z_B/k; forced L >= ceil(Z_B/k). Table uses Zmin=ceil(q/2), kmax=floor(m/16)');
  console.log('C3    q | Zmin | kmax | forced L >= ceil(Zmin/kmax) | needed L <= (forced-1) | gap');
  for (const q of [100, 1e4, 1e6]) {
    const m = q + 1;
    const Zmin = Math.ceil(q / 2), kmax = Math.floor(m / 16);
    const forced = Math.ceil(Zmin / kmax);
    console.log(`C3 ${String(q).padStart(7)} | ${Zmin} | ${kmax} | ${forced} | ${forced - 1} | exactly 1 fiber`);
  }
  // Natural charge map, empirical: single-swap repairs of Singer q=7 (k=1):
  // every missing class charges to the single deleted mark, so L_emp = Z_B.
  const D7 = [0, 1, 3, 13, 32, 36, 43, 52], v7 = 57, m7 = D7.length, T7 = 28;
  const { diffPair } = defectData(D7, v7);
  // Core realizing pair per class: the unique pair in D with difference d or v-d.
  const corePair = new Map();
  for (let d = 1; d <= T7; d++) {
    const p = diffPair.has(d) ? diffPair.get(d) : diffPair.get(v7 - d);
    assert(p !== undefined, 'core realizes every class');
    corePair.set(d, p);
  }
  let nRep = 0, fiberMax = 0, fiberSum = 0;
  for (let di = 0; di < m7; di++) for (let x = 0; x < v7; x++) {
    if (D7.includes(x)) continue;
    const B = D7.filter((_, i) => i !== di).concat([x]).sort((a, b) => a - b);
    if (!isSidon(B)) continue;
    nRep++;
    const { r } = defectData(B, v7);
    let Z = 0;
    for (let d = 1; d <= T7; d++) {
      if (r.get(d) !== 0) continue;
      Z++;
      const [a, b] = corePair.get(d);
      assert(a === D7[di] || b === D7[di], 'missing class charges to the deleted mark');
    }
    // k=1: the single deleted mark carries fiber Z_B = L_emp.
    if (Z > fiberMax) fiberMax = Z;
    fiberSum += Z;
  }
  console.log(`C3 natural charge map, single-swap repairs Singer q=7: ${nRep} repairs; L_emp = Z_B: max=${fiberMax}, mean=${(fiberSum / nRep).toFixed(2)} (m=8; trivial cap 2m-2=14; vs <= 7 needed asymptotically)`);
  // Random multi-deletion repairs at q=7, k=2,3: fibers stay macroscopic.
  let seed = 12345;
  const rnd = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x7fffffff; };
  for (const k of [2, 3]) {
    let tried = 0, found = 0, fmax = 0, fsum = 0;
    while (found < 40 && tried < 4000) {
      tried++;
      const del = new Set();
      while (del.size < k) del.add(Math.floor(rnd() * m7));
      const ins = new Set();
      while (ins.size < k) { const y = Math.floor(rnd() * v7); if (!D7.includes(y)) ins.add(y); }
      const B = D7.filter((_, i) => !del.has(i)).concat([...ins]).sort((a, b) => a - b);
      if (!isSidon(B)) continue;
      found++;
      const { r } = defectData(B, v7);
      const fiber = new Map();
      for (let d = 1; d <= T7; d++) {
        if (r.get(d) !== 0) continue;
        const [a, b] = corePair.get(d);
        const hit = [a, b].filter((y) => del.has(D7.indexOf(y)));
        assert(hit.length >= 1, 'missing class has a deleted endpoint in core pair');
        const key = hit[0];
        fiber.set(key, (fiber.get(key) || 0) + 1);
      }
      const mf = Math.max(...fiber.values());
      if (mf > fmax) fmax = mf;
      fsum += mf;
    }
    console.log(`C3 random ${k}-deletion repairs Singer q=7: ${found} valid; max fiber max=${fmax}, mean=${(fsum / Math.max(1, found)).toFixed(2)} (k=${k}; pigeonhole floor ceil(Z_B/${k}) is the operative scale)`);
  }
  console.log('C3 note: UB-2 as a hole-mass cap is vacuous for EVERY charge map (k L H >= Z_B H >= sum w). As a deletion floor it needs uniform L <= 7; the pigeonhole forces L >= 8 for any subcritical saturating repair. The charging route is closed by arithmetic, not by a missing proof.');
})();

// --- C4. The 2.53% floor vs the 6.25% subcritical threshold. ---
(function sectionC4() {
  const floor = (5 - 2 * Math.sqrt(6)) / 4, threshold = 1 / 16;
  console.log(`C4 written single-insertion floor: ${floor.toFixed(6)} (${(floor * 100).toFixed(3)}%) vs subcritical threshold ${threshold} (6.25%); factor short: ${(threshold / floor).toFixed(4)}x`);
  console.log('C4 note: the written floor is BELOW the subcritical threshold, so it cannot push saturation out of the subcritical regime. UIL (open) is exactly the lemma that would: empirical minK_1/m is 0.071-0.145 at q=7..61, mean ~0.22 (DEFECT-STABILITY.md §4.1, cited).');
})();

console.log('ALL TRANSPORT-COST CHECKS PASSED');
