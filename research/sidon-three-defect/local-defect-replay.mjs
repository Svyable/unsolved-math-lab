// Local defect bound + four-mark pairing lemma — exact replay.
// Burner (f): LOCAL-DEFECT-BOUND.md + FOUR-MARK-PAIRING.md.
// Node stdlib only. Exact integer arithmetic wherever the claim is exact;
// floating point only in the explicitly asymptotic scaling tables (c)-(d).
// Run: node research/sidon-three-defect/local-defect-replay.mjs
'use strict';
const assert = (b, m) => { if (!b) throw new Error('FAIL: ' + m); };
const C2 = n => n * (n - 1) / 2;

// ---------- seeded PRNG ----------
function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ---------- Sidon helpers (positive integer differences) ----------
function isSidon(B) {
  const seen = new Set();
  for (let i = 0; i < B.length; i++) for (let j = i + 1; j < B.length; j++) {
    const d = B[j] - B[i];
    if (seen.has(d)) return false;
    seen.add(d);
  }
  return true;
}
// Greedy random Sidon set of target size in [0, v-1]. New differences are
// checked against each other as well as against old ones (the a+a'=2x bug:
// two new differences from one added point can collide with each other).
function greedySidon(v, target, rnd) {
  const B = [], diffs = new Set();
  let guard = 0;
  while (B.length < target && guard++ < 200000) {
    const x = Math.floor(rnd() * v);
    if (B.includes(x)) continue;
    const nd = B.map(b => Math.abs(x - b));
    const ndSet = new Set(nd);
    if (ndSet.size !== nd.length) continue;          // new-new collision
    if (nd.some(d => diffs.has(d))) continue;        // new-old collision
    B.push(x); nd.forEach(d => diffs.add(d));
  }
  if (B.length < target) return null;
  B.sort((a, b) => a - b);
  assert(isSidon(B), 'greedy produced non-Sidon set');
  return B;
}
// r_B(d) with POSITIVE INTEGER differences; also the realizing pairs.
function defectData(B, v) {
  const diffPair = new Map(); // d -> [i,j] indices into B, d in [1, v-1]
  for (let i = 0; i < B.length; i++) for (let j = i + 1; j < B.length; j++)
    diffPair.set(B[j] - B[i], [B[i], B[j]]);
  const r = new Map(), pairs = new Map();
  for (let d = 1; d <= (v - 1) / 2; d++) {
    const a = diffPair.has(d), b = diffPair.has(v - d);
    r.set(d, (a ? 1 : 0) + (b ? 1 : 0));
    pairs.set(d, [a ? diffPair.get(d) : null, b ? diffPair.get(v - d) : null]);
  }
  return { r, pairs, diffPair };
}
function countZP(B, v) {
  const { r } = defectData(B, v);
  let Z = 0, P = 0;
  for (const [, v2] of r) { if (v2 === 0) Z++; else if (v2 === 2) P++; }
  return { Z, P };
}

// =====================================================================
// (a) Correction algebra, exact: v - (m^2-m+1) = -2q d - d - d^2
//     for v = q^2+q+1, m = q+1+d. Also the O(q^{3/2}) bound.
// =====================================================================
let nCorr = 0;
for (let q = 2; q <= 200; q++) {
  const v = q * q + q + 1;
  const dmax = Math.floor(2 * Math.sqrt(q)) + 1;
  for (let d = -dmax; d <= dmax; d++) {
    const m = q + 1 + d;
    if (m < 2) continue;
    const lhs = v - (m * m - m + 1);
    const rhs = -2 * q * d - d - d * d;
    assert(lhs === rhs, `correction algebra q=${q} d=${d}: ${lhs} vs ${rhs}`);
    assert(Math.abs(lhs) <= 2 * q * Math.abs(d) + d * d + Math.abs(d), 'corr bound');
    nCorr++;
  }
}
console.log(`(a) correction algebra v-(m^2-m+1) = -2qd-d-d^2 exact in ${nCorr} cases`);

// =====================================================================
// (b) Correction scaling (float table): corr/(qH) ~ 2*gamma0 * H/q^{3/2}
//     with delta = round(gamma0*sqrt(q)), gamma0 = 2*sqrt(2)/3.
// =====================================================================
const gamma0 = 2 * Math.sqrt(2) / 3;
console.log('(b) correction/(qH) vs H/q^{3/2}  (delta = round(gamma0 sqrt q))');
for (const q of [1e2, 1e4, 1e6]) {
  const v = q * q + q + 1, d = Math.round(gamma0 * Math.sqrt(q));
  const m = q + 1 + d, corr = Math.abs(v - (m * m - m + 1));
  const row = [];
  for (const c of [0.001, 0.01, 0.05, 0.1]) {
    const H = c * Math.pow(q, 1.5);
    row.push(`${c}: ${(H * H * corr / v / (q * H)).toFixed(5)}`);
  }
  console.log(`  q=${q} (delta=${d})  ` + row.join('  '));
}

// =====================================================================
// (c) (l-mean)^2/(2q) -> 1 as H/q^{3/2} -> 0. Coordinator's checkpoint:
//     0.9859 at H/q^{3/2} = 0.01. Verify firsthand.
// =====================================================================
console.log('(c) (l-mean)^2/(2q), l = sqrt(2) sqrt(q), mean = mH/v');
for (const q of [1e4, 1e6]) {
  const v = q * q + q + 1, d = Math.round(gamma0 * Math.sqrt(q)), m = q + 1 + d;
  const row = [];
  for (const c of [0.001, 0.01, 0.05, 0.1]) {
    const H = c * Math.pow(q, 1.5), mu = m * H / v, l = Math.SQRT2 * Math.sqrt(q);
    row.push(`${c}: ${(((l - mu) * (l - mu)) / (2 * q)).toFixed(4)}`);
  }
  console.log(`  q=${q}  ` + row.join('  '));
}
{ // exact checkpoint at the coordinator's numbers
  const q = 1e6, v = q * q + q + 1, d = Math.round(gamma0 * Math.sqrt(q));
  const m = q + 1 + d, H = 0.01 * Math.pow(q, 1.5), mu = m * H / v;
  const ratio = Math.pow(Math.SQRT2 * Math.sqrt(q) - mu, 2) / (2 * q);
  console.log(`  checkpoint q=1e6 c=0.01: ratio=${ratio.toFixed(4)} (coordinator: 0.9859)`);
  assert(Math.abs(ratio - 0.9859) < 0.001, 'checkpoint 0.9859');
}

// =====================================================================
// (d) Generalized variance identity WITH correction, exact integers,
//     on Sidon sets with delta != 0 (unmatched modulus).
//     v^2-scaled: sum_c (v X_c - mH)^2
//       = v(m-1)H(v-H) + v H^2 (v-m^2+m-1) + 2 v^2 sum_{d<H}(H-d)(r-1).
//     Also: without the correction term the identity fails by exactly
//     v H^2 (v-m^2+m-1).
// =====================================================================
let nVar = 0, nVarCorr = 0;
for (const q of [2, 3, 4, 5, 7, 8]) {
  const v = q * q + q + 1;
  for (const delta of [-1, 0, 1, 2]) {
    const m = q + 1 + delta;
    if (m < 3) continue;
    const rnd = mulberry32(1000 * q + 10 * (delta + 2));
    for (let t = 0; t < 6; t++) {
      const B = greedySidon(v, m, rnd);
      if (!B) continue;
      const { r } = defectData(B, v);
      for (const H of [3, 5, 7, 9, 11]) {
        if (H > (v + 1) / 2) continue;
        // X_c for cyclic windows [c, c+H-1]
        let lhs = 0;
        const inB = new Set(B);
        for (let c = 0; c < v; c++) {
          let X = 0;
          for (let k = 0; k < H; k++) if (inB.has((c + k) % v)) X++;
          lhs += (v * X - m * H) * (v * X - m * H);
        }
        let defectSum = 0;
        for (let d = 1; d < H; d++) defectSum += (H - d) * (r.get(d) - 1);
        const native = v * (m - 1) * H * (v - H);
        const corr = v * H * H * (v - (m * m - m + 1));
        const rhs = native + corr + 2 * v * v * defectSum;
        assert(lhs === rhs, `variance+corr q=${q} d=${delta} H=${H}: ${lhs} vs ${rhs}`);
        nVar++;
        if (delta !== 0) {
          assert(lhs - (native + 2 * v * v * defectSum) === corr, 'corr discrepancy');
          nVarCorr++;
        }
      }
    }
  }
}
console.log(`(d) variance identity with correction exact in ${nVar} cases (${nVarCorr} with delta!=0)`);

// =====================================================================
// (e) Pairing lemma: classification, involution, injectivity, shared
//     bound, dichotomy identity, carrying capacity — exact, finite.
// =====================================================================
function classify(B, v, H) {
  const { r, pairs } = defectData(B, v);
  const out = { P_H: 0, shared: 0, sharedLow: 0, sharedHigh: 0, caseA: 0, caseB: 0, caseC: 0 };
  const partner = new Map(); // d -> d# (cross-pairing class), for 4-mark d
  const cls = new Map();     // d -> 'shared'|'A'|'B'|'C'
  const fourMarks = new Map();
  for (let d = 1; d <= (v - 1) / 2; d++) {
    if (r.get(d) !== 2) continue;
    const [p1, p2] = pairs.get(d); // p1: diff d = [x, x+d]; p2: diff v-d = [y, y+v-d]
    const [x, xpd] = p1, [y, ypv] = p2;
    assert(xpd - x === d && ypv - y === v - d, 'pair diffs');
    assert(y < d, 'seam low y<d');
    const marks = [x, xpd, y, ypv].sort((a, b) => a - b);
    const distinct = new Set(marks).size;
    if (distinct < 4) {
      // shared: exactly one of x==y, x+d == y+v-d (both impossible: d=v/2)
      const lowShare = (x === y), highShare = (xpd === ypv);
      assert(lowShare !== highShare, `shared xor d=${d}`);
      assert(distinct === 3, 'shared => 3 marks');
      cls.set(d, 'shared');
      if (d < H) { out.shared++; if (lowShare) out.sharedLow++; else out.sharedHigh++; }
      continue;
    }
    const [w1, w2, w3, w4] = marks;
    // realizing pairing is (b) or (c), never (a) {w1,w2},{w3,w4}
    const isC = (x === w1 && xpd === w4) || (x === w2 && xpd === w3);
    const isB = (x === w1 && xpd === w3) || (x === w2 && xpd === w4);
    assert(isC !== isB, `pairing (b)-xor-(c) d=${d}`);
    // cross-pairing differences: (b) and (c) have the SAME sum w3+w4-w1-w2.
    const sumBC = w3 + w4 - w1 - w2;
    assert(sumBC === v, `cross sum = v d=${d}`);
    let dSharp;
    if (isC) { // case A: realizing (c) outer/inner; partner via (b)
      cls.set(d, 'A');
      dSharp = Math.min(w3 - w1, w4 - w2);
      assert(dSharp > d, `case-A partner > d (d=${d}, d#=${dSharp})`);
      assert(w3 - w2 === d, 'case-A inner diff = d');
    } else {   // cases B/C: realizing (b); partner via (c)
      dSharp = Math.min(w4 - w1, w3 - w2);
      assert(dSharp < d, `case-B/C partner < d (d=${d}, d#=${dSharp})`);
      // distinguish B vs C by x vs y
      if (x < y) { cls.set(d, 'B'); assert(y < xpd, 'case-B interleave'); }
      else { cls.set(d, 'C'); assert(xpd > ypv, 'case-C interleave'); assert(x > y, 'case-C x>y'); }
    }
    partner.set(d, dSharp);
    fourMarks.set(d, marks);
    assert(r.get(dSharp) === 2, `partner is duplicated d=${d} -> ${dSharp}`);
    if (d < H) {
      out.P_H++;
      if (cls.get(d) === 'A') out.caseA++;
      else if (cls.get(d) === 'B') out.caseB++;
      else out.caseC++;
    }
  }
  // involution: partner of partner = self; types swap A <-> B/C.
  for (const [d, dSharp] of partner) {
    assert(partner.get(dSharp) === d, `involution d=${d}`);
    assert(fourMarks.get(dSharp).join() === fourMarks.get(d).join(), 'same four marks');
    if (cls.get(d) === 'A') assert(cls.get(dSharp) === 'B' || cls.get(dSharp) === 'C', 'A->B/C');
    else assert(cls.get(dSharp) === 'A', 'B/C->A');
  }
  // injectivity of phi on case-A and psi on case-B/C (implied by involution,
  // checked directly): distinct d, same partner impossible.
  const seenPhi = new Map(), seenPsi = new Map();
  for (const [d, dSharp] of partner) {
    if (cls.get(d) === 'A') {
      assert(!seenPhi.has(dSharp), `phi collision at ${dSharp}`);
      seenPhi.set(dSharp, d);
    } else {
      assert(!seenPsi.has(dSharp), `psi collision at ${dSharp}`);
      seenPsi.set(dSharp, d);
    }
  }
  // shared bound: at most one d per witness y (low) / z (high).
  const lowWit = new Map(), highWit = new Map();
  for (const [d, c] of cls) {
    if (c !== 'shared') continue;
    const [p1, p2] = pairs.get(d);
    if (p1[0] === p2[0]) {
      const y = p1[0];
      assert(!lowWit.has(y), `one d per low witness y=${y}`);
      lowWit.set(y, d);
    } else {
      const z = p1[1];
      assert(z === p2[1], 'high share mark');
      assert(!highWit.has(z), `one d per high witness z=${z}`);
      highWit.set(z, d);
    }
  }
  return { out, cls, partner, lowWit, highWit };
}

const fixtures = [
  { name: 'Singer q=2', B: null, q: 2, singer: true },
  { name: 'Singer q=3', B: null, q: 3, singer: true },
  { name: 'Singer q=4', B: null, q: 4, singer: true },
  { name: 'Singer q=5', B: null, q: 5, singer: true },
  { name: 'Singer q=7', B: null, q: 7, singer: true },
  { name: 'conc q=4 {0,1,5,17,20}', B: [0, 1, 5, 17, 20], q: 4 },
  { name: 'conc q=5 {0,2,7,11,29,30}', B: [0, 2, 7, 11, 29, 30], q: 5 },
  { name: 'conc q=7 {0,2,7,25,39,52,55,56}', B: [0, 2, 7, 25, 39, 52, 55, 56], q: 7 },
];
// classical Singer sets from the cyclic-defect replay's GF construction are
// heavy; use small known perfect difference sets (v=7,13,21,31,57).
const singerSets = {
  2: [0, 1, 3], 3: [0, 1, 4, 6], 4: [0, 1, 4, 14, 16],
  5: [0, 1, 4, 10, 12, 17], 7: [0, 9, 16, 20, 39, 49, 51, 52],
};
// NB: [0,1,4,14,16,34,37] is often mis-cited for v=57; it is NOT Sidon
// (differences 33 and 3 repeat). The q=7 set above was found by randomized
// greedy search (/tmp/find57.mjs, seed 315) and verified to cover all 28
// cyclic classes exactly once.
console.log('(e) pairing classification (H = floor(v/4)):');
console.log('  fixture | P_B(H) S_s C_s A_s A>=H A_macro | P_B Z_B | dichotomy 2C_s+A>=H+S_s=P_B(H)');
for (const fx of fixtures) {
  const q = fx.q, v = q * q + q + 1;
  const B = fx.B || singerSets[q];
  assert(isSidon(B), fx.name + ' Sidon');
  assert(B.length === q + 1, fx.name + ' size');
  const H = Math.floor(v / 4);
  const { out, cls, partner, lowWit, highWit } = classify(B, v, H);
  const { Z, P } = countZP(B, v);
  assert(Z === P, fx.name + ' Z=P at matched modulus');
  const Cs = out.caseB + out.caseC, As = out.caseA;
  // A>=H: case-A short classes whose partner is >= H; A_macro: partner >= v/4.
  let AgeH = 0, Amacro = 0;
  for (const [d, c] of cls) {
    if (c === 'A' && d < H) {
      if (partner.get(d) >= H) AgeH++;
      if (partner.get(d) >= Math.floor(v / 4)) Amacro++;
    }
  }
  // Total short duplicated classes = 4-mark short (P_H) + shared short.
  // 4-mark identity: P_H = A_s + C_s and A_s = C_s + A>=H (involution),
  // hence P_B(H) = 2*C_s + A>=H + S_s exactly.
  const PtotH = out.P_H + out.shared;
  assert(out.P_H === As + Cs, `${fx.name}: P_H = A_s + C_s`);
  assert(As === Cs + AgeH, `${fx.name}: A_s = C_s + A>=H`);
  assert(2 * Cs + AgeH + out.shared === PtotH,
    `${fx.name} dichotomy: 2*${Cs}+${AgeH}+${out.shared} != ${PtotH}`);
  assert(out.shared <= lowWit.size + highWit.size, 'shared witnesses');
  // shared witnesses lie in the strips for SHORT shared classes (y<d<H,
  // z>v-H): count them against the strip sizes.
  let shortLow = 0, shortHigh = 0;
  for (const [y, d] of lowWit) { assert(y < d, 'low witness y<d'); if (d < H) shortLow++; }
  for (const [z, d] of highWit) { assert(z >= v - d, 'high witness z>=v-d'); if (d < H) shortHigh++; }
  assert(shortLow <= B.filter(x => x < H).length, 'short low-shared <= left strip size');
  assert(shortHigh <= B.filter(x => x > v - H).length, 'short high-shared <= right strip size');
  console.log(`  ${fx.name} | ${PtotH} ${out.shared} ${Cs} ${As} ${AgeH} ${Amacro} | ${P} ${Z} | ${2 * Cs + AgeH + out.shared}=${PtotH} OK`);
}
// random Sidon sets: same checks at matched and unmatched moduli.
let nRand = 0;
for (const q of [3, 4, 5, 7]) {
  const v = q * q + q + 1;
  for (const delta of [0, 1, 2]) {
    const m = q + 1 + delta;
    const rnd = mulberry32(777 * q + 13 * delta);
    for (let t = 0; t < 8; t++) {
      const B = greedySidon(v, m, rnd);
      if (!B) continue;
      const H = Math.floor(v / 4);
      const { out, cls, partner } = classify(B, v, H);
      const Cs = out.caseB + out.caseC;
      let AgeH = 0;
      for (const [d, c] of cls) if (c === 'A' && d < H && partner.get(d) >= H) AgeH++;
      assert(out.P_H === out.caseA + Cs, `rand 4-mark identity q=${q} d=${delta}`);
      assert(out.caseA === Cs + AgeH, `rand involution count q=${q} d=${delta}`);
      assert(2 * Cs + AgeH + out.shared === out.P_H + out.shared, `rand dichotomy q=${q} d=${delta}`);
      nRand++;
    }
  }
}
console.log(`  random Sidon sets: dichotomy + involution + injectivity exact in ${nRand} sets`);

// (f) carrying capacity: max short pairs per point, middle vs strip.
console.log('(f) carrying capacity: max #{y in B: 0<|x-y|<H} per point');
for (const fx of fixtures.filter(f => f.B)) {
  const q = fx.q, v = q * q + q + 1, B = fx.B, H = Math.floor(v / 4);
  let maxMid = 0, maxStrip = 0, totMid = 0, nMid = 0;
  for (const x of B) {
    const n = B.filter(y => y !== x && Math.abs(x - y) < H).length;
    if (x >= 2 * H && x <= v - 2 * H) { maxMid = Math.max(maxMid, n); totMid += n; nMid++; }
    else maxStrip = Math.max(maxStrip, n);
  }
  console.log(`  ${fx.name}: middle max=${maxMid} (mean ${(nMid ? (totMid / nMid).toFixed(2) : '-')}, n=${nMid}), strip max=${maxStrip}`);
}

// =====================================================================
// (g) Finite local-bound chain on the concentrated sets:
//     variance >= (H-l+1)(cluster - mean)^2; excess = variance - baseline;
//     P_B(H) >= excess/(2H). Exact rationals via v^2 scaling where exact.
// =====================================================================
console.log('(g) finite local-bound chain on concentrated sets (exact ints, v^2-scaled)');
for (const fx of fixtures.filter(f => f.B)) {
  const q = fx.q, v = q * q + q + 1, B = fx.B, m = B.length;
  // Joined cluster J: the two end strips glued across the cut, as a cyclic
  // interval [v-wR, v-1] u [0, wL). Strip widths from the earlier replay's
  // concentrated sets (end marks only; bulk marks excluded).
  const strips = { 4: [2, 2], 5: [3, 3], 7: [3, 6] }[q];
  const [wL, wR] = strips;
  const ell = wL + wR; // length of joined cyclic interval J
  const clus = B.filter(x => x < wL || x >= v - wR).length;
  for (const H of [11, 13, 15]) {
    if (H <= ell || H > (v + 1) / 2) continue;
    const { r } = defectData(B, v);
    const inB = new Set(B);
    let lhs = 0; // sum_c (v X_c - mH)^2
    for (let c = 0; c < v; c++) {
      let X = 0;
      for (let k = 0; k < H; k++) if (inB.has((c + k) % v)) X++;
      lhs += (v * X - m * H) * (v * X - m * H);
    }
    let defectSum = 0;
    for (let d = 1; d < H; d++) defectSum += (H - d) * (r.get(d) - 1);
    const native = v * (m - 1) * H * (v - H);
    const corr = v * H * H * (v - (m * m - m + 1));
    assert(lhs === native + corr + 2 * v * v * defectSum, 'chain variance identity');
    // windows containing J: H-ell+1 of them, each X_c >= clus; mean mu = mH/v.
    // v^2-scaled lower bound: (H-ell+1)(v*clus - mH)^2 <= lhs (both sides >=0
    // since v*clus > mH at these parameters; assert it).
    const meanNum = m * H;
    assert(v * clus > meanNum, 'cluster beats mean');
    const lb = (H - ell + 1) * (v * clus - meanNum) * (v * clus - meanNum);
    assert(lhs >= lb, 'J-window lower bound');
    const { P } = countZP(B, v);
    let PH = 0;
    for (let d = 1; d < H; d++) if (r.get(d) === 2) PH++;
    // excess (v^2-scaled) = lhs - native - corr = 2 v^2 defectSum
    const excess = 2 * v * v * defectSum;
    assert(excess <= 2 * v * v * H * PH, 'excess <= 2 v^2 H P_B(H)');
    console.log(`  ${fx.name} H=${H} ell=${ell} clus=${clus}: var/(qH)=${(lhs / (v * v) / (q * H)).toFixed(2)}` +
      ` base/(qH)=${((native + corr) / (v * v) / (q * H)).toFixed(2)}` +
      ` excess/(qH)=${(excess / (v * v) / (q * H)).toFixed(2)} P_B(H)/q=${(PH / q).toFixed(2)} P_B=${P}`);
  }
}
console.log('ALL REPLAY CHECKS PASSED');
