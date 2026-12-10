// Defect-transport contradiction — exact replay.
// Burner (transport-contradiction), Sven item #4:
//   (a) isolation count at saturation: short case-A classes forced by
//       endpoint concentration predominantly have isolated inner pairs;
//   (b) real structural upper bound on bulk partners (doubled classes
//       at or above h) vs the injected count.
// Node stdlib only. Exact integer arithmetic wherever the claim is exact;
// floating point only in the explicitly asymptotic scaling table (§E).
// Run: node research/sidon-three-defect/defect-transport-contradiction-replay.mjs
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
// r_B(d) with POSITIVE INTEGER differences; also the realizing pairs.
function defectData(B, v) {
  const diffPair = new Map(); // d -> [i,j], d in [1, v-1]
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
  for (const [, x] of r) { if (x === 0) Z++; else if (x === 2) P++; }
  return { Z, P };
}
// Z(H) = #missing classes below H; Pge(h) = #doubled classes at >= h.
function countZBelow(B, v, H) {
  const { r } = defectData(B, v);
  let Z = 0;
  for (let d = 1; d < H && d <= (v - 1) / 2; d++) if (r.get(d) === 0) Z++;
  return Z;
}
function countPAtOrAbove(B, v, h) {
  const { r } = defectData(B, v);
  let P = 0;
  for (let d = h; d <= (v - 1) / 2; d++) if (r.get(d) === 2) P++;
  return P;
}
function defectH(B, v, H) {
  const { r } = defectData(B, v);
  let s = 0;
  for (let d = 1; d < H; d++) s += (H - d) * (r.get(d) - 1);
  return s;
}
// Cyclic window variance identity (matched modulus, exact integers):
// sum_c (X_c - mH/v)^2 = (m-1)H(1-H/v) + 2 Defect_H, v^2-scaled.
function varianceLHS(B, v, H) {
  const m = B.length, inB = new Set(B);
  let lhs = 0;
  for (let c = 0; c < v; c++) {
    let X = 0;
    for (let k = 0; k < H; k++) if (inB.has((c + k) % v)) X++;
    lhs += (v * X - m * H) * (v * X - m * H);
  }
  return lhs;
}
function varianceRHS(B, v, H) {
  const m = B.length;
  return v * (m - 1) * H * (v - H) + 2 * v * v * defectH(B, v, H);
}

// ---------- classification with quadruples ----------
// For every doubled class d: kind 'shared' | 'A' | 'B' | 'C'; for four-mark
// classes the sorted quadruple [l,a,b,r], the partner class, and (case A)
// the crossing lengths b-l, r-a. Mirrors the classify() of
// local-defect-replay.mjs (commit 10f708e), extended with quadruples.
function classifyQ(B, v) {
  const { r, pairs } = defectData(B, v);
  const cls = new Map();      // d -> kind
  const quad = new Map();     // d -> [l,a,b,r] for four-mark d
  const partner = new Map();  // d -> d# for four-mark d
  for (let d = 1; d <= (v - 1) / 2; d++) {
    if (r.get(d) !== 2) continue;
    const [p1, p2] = pairs.get(d);
    const [x, xpd] = p1, [y, ypv] = p2;
    assert(xpd - x === d && ypv - y === v - d, 'pair diffs');
    assert(y < d, 'seam low y<d');
    const marks = [x, xpd, y, ypv].sort((a, b) => a - b);
    const distinct = new Set(marks).size;
    if (distinct < 4) {
      assert(distinct === 3, 'shared => 3 marks');
      assert((x === y) !== (xpd === ypv), 'shared xor');
      cls.set(d, 'shared');
      continue;
    }
    const [w1, w2, w3, w4] = marks;
    // Inner-pair length s = w3-w2 is always < v/2: (r-l) > s and (r-l)+s = v.
    // Hence a short case-A class always has a SHORT inner pair (s < H) and
    // a SEAM outer pair (r-l = v-s > v-H); the "flipped" kind (s > v-H)
    // is impossible, since it would need v-H < r-l < H, i.e. v < 2H.
    assert(1 <= w3 - w2 && w3 - w2 <= (v - 1) / 2, `inner length < v/2 d=${d}`);
    const isC = (x === w1 && xpd === w4) || (x === w2 && xpd === w3);
    const isB = (x === w1 && xpd === w3) || (x === w2 && xpd === w4);
    assert(isC !== isB, `pairing (b)-xor-(c) d=${d}`);
    assert(w3 + w4 - w1 - w2 === v, `cross sum = v d=${d}`);
    let dSharp;
    if (isC) { // case A: realizing (c) outer/inner; partner via (b)
      cls.set(d, 'A');
      dSharp = Math.min(w3 - w1, w4 - w2);
      assert(dSharp > d, `case-A partner > d (d=${d}, d#=${dSharp})`);
      assert(w3 - w2 === d, 'case-A inner diff = d');
      // crossing lengths both exceed d (b<r gives r-a>d; s>=1 gives b-l>d)
      assert(w3 - w1 > d && w4 - w2 > d, `case-A crossings > d (d=${d})`);
    } else {   // cases B/C: realizing (b); partner via (c)
      dSharp = Math.min(w4 - w1, w3 - w2);
      assert(dSharp < d, `case-B/C partner < d (d=${d}, d#=${dSharp})`);
      if (x < y) { cls.set(d, 'B'); assert(y < xpd, 'case-B interleave'); }
      else { cls.set(d, 'C'); assert(xpd > ypv, 'case-C interleave'); assert(x > y, 'case-C x>y'); }
    }
    partner.set(d, dSharp);
    quad.set(d, [w1, w2, w3, w4]);
    assert(r.get(dSharp) === 2, `partner is duplicated d=${d} -> ${dSharp}`);
  }
  for (const [d, dSharp] of partner) {
    assert(partner.get(dSharp) === d, `involution d=${d}`);
    assert(quad.get(dSharp).join() === quad.get(d).join(), 'same four marks');
    if (cls.get(d) === 'A') assert(cls.get(dSharp) === 'B' || cls.get(dSharp) === 'C', 'A->B/C');
    else assert(cls.get(dSharp) === 'A', 'B/C->A');
  }
  return { cls, quad, partner, r };
}

// Isolation analysis at threshold h for the case-A classes with d < H.
// Returns {As, nonIsoL, nonIsoR, nonIso, iso, injected} where injected is
// the set of distinct partner classes >= h from isolated case-A classes.
// The charging maps are checked directly: no two left-non-isolated
// classes share the same (l,a) pair; no two right-non-isolated classes
// share the same (a,r) pair.
function isolationAt(B, v, H, h, cl) {
  const { cls, quad, partner } = cl;
  let As = 0;
  const leftPairs = new Map(), rightPairs = new Map();
  const injected = new Set();
  let nonIsoL = 0, nonIsoR = 0, iso = 0;
  for (const [d, c] of cls) {
    if (c !== 'A' || d >= H) continue;
    As++;
    const [l, a, b, r] = quad.get(d);
    const bl = b - l, ra = r - a;
    assert(bl > d && ra > d, 'crossings exceed d');
    const leftBad = bl < h, rightBad = ra < h;
    assert(!(leftBad && rightBad), 'both crossings < h impossible (sum v)');
    if (leftBad) {
      nonIsoL++;
      const s = a - l;
      assert(1 <= s && s < h, `left close-pair diff in [1,h): s=${s} h=${h}`);
      const key = `${l},${a}`;
      assert(!leftPairs.has(key), `left charging collision at (${l},${a})`);
      leftPairs.set(key, d);
    }
    if (rightBad) {
      nonIsoR++;
      const t = r - a;
      assert(1 <= t && t < h, `right close-pair diff in [1,h): t=${t} h=${h}`);
      const key = `${a},${r}`;
      assert(!rightPairs.has(key), `right charging collision at (${a},${r})`);
      rightPairs.set(key, d);
    }
    if (!leftBad && !rightBad) {
      iso++;
      const dSharp = partner.get(d);
      assert(dSharp >= h && dSharp > d, 'isolated partner >= h and > d');
      injected.add(dSharp);
    }
  }
  assert(nonIsoL <= h - 1, `left count <= h-1: ${nonIsoL} vs ${h - 1}`);
  assert(nonIsoR <= h - 1, `right count <= h-1: ${nonIsoR} vs ${h - 1}`);
  assert(nonIsoL + nonIsoR <= 2 * (h - 1), 'total non-isolated <= 2(h-1)');
  assert(iso === As - nonIsoL - nonIsoR, 'iso = As - nonIso');
  assert(iso >= As - 2 * (h - 1), 'isolation lower bound');
  return { As, nonIsoL, nonIsoR, nonIso: nonIsoL + nonIsoR, iso, injected };
}

// =====================================================================
// (A) Exhaustive: sum-uniqueness + charging maps on ALL nonempty linear
//     Sidon sets on odd circles v <= 19 (same corpus as eb65857:
//     10,262 sets). The isolation lemma is scale-free, so it is checked
//     for every case-A class (all d) as well as short ones (d < H).
// =====================================================================
console.log('(A) exhaustive isolation + sum-uniqueness, odd v <= 19');
let nSets = 0, nDouble = 0, nCaseA = 0, nSumChecks = 0;
for (let v = 3; v <= 19; v += 2) {
  for (let mask = 1; mask < (1 << v); mask++) {
    const A = [];
    for (let k = 0; k < v; k++) if (mask >> k & 1) A.push(k);
    const D = new Map();
    let ok = true;
    for (let i = 0; i < A.length && ok; i++) for (let j = i + 1; j < A.length; j++) {
      const d = A[j] - A[i];
      if (D.has(d)) { ok = false; break; }
      D.set(d, [A[i], A[j]]);
    }
    if (!ok) continue;
    nSets++;
    // sum-uniqueness: no two DISTINCT unordered pairs of marks share a sum.
    const sumMap = new Map();
    for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) {
      const s = A[i] + A[j], key = s;
      if (sumMap.has(key)) {
        const [p, q] = sumMap.get(key);
        assert(p === A[i] && q === A[j], `sum collision: {${p},${q}} vs {${A[i]},${A[j]}}`);
      } else sumMap.set(key, [A[i], A[j]]);
      nSumChecks++;
    }
    const cl = classifyQ(A, v);
    const H = Math.floor(v / 4);
    for (const [, c] of cl.cls) if (c === 'A') nCaseA++;
    for (const [, x] of cl.r) if (x === 2) nDouble++;
    // isolation at every h in the ladder, short and all-scale.
    for (const h of [1, 2, 3, 4, 5]) {
      isolationAt(A, v, H, h, cl);
      // all-scale version: H = T+1 so every case-A class is "short".
      isolationAt(A, v, (v + 1) / 2, h, cl);
    }
    // injected partners from isolated classes are distinct (injective map).
    for (const h of [2, 3]) {
      const { injected } = isolationAt(A, v, H, h, cl);
      // distinctness is by construction (a Set); check each is doubled.
      for (const d of injected) assert(cl.r.get(d) === 2, 'injected partner doubled');
    }
  }
}
console.log(`  sets=${nSets} doubled=${nDouble} caseA=${nCaseA} sum-pairs-checked=${nSumChecks}`);
console.log('  sum-uniqueness exact; left/right charging injective; non-isolated <= 2(h-1) exact at h=1..5, short and all-scale');

// =====================================================================
// (B) Fixtures: endpoint-concentrated sets (CYCLIC-DEFECTS.md §8(d)) +
//     Singer controls. Full (a)/(b) table at H = floor(v/4), h = floor(sqrt q).
//     Exact finite form of the variance cap:
//       #doubled[h, floor(H/2)] * (H - floor(H/2))
//         <= Defect_H + h*H + H*Z(H)
//     (Defect_H <= (H^2-H)/2 is checked exactly in §D.)
// =====================================================================
const singerSets = {
  2: [0, 1, 3], 3: [0, 1, 4, 6], 4: [0, 1, 4, 14, 16],
  5: [0, 1, 4, 10, 12, 17], 7: [0, 9, 16, 20, 39, 49, 51, 52],
};
const fixtures = [
  { name: 'conc q=4', B: [0, 1, 5, 17, 20], q: 4 },
  { name: 'conc q=5', B: [0, 2, 7, 11, 29, 30], q: 5 },
  { name: 'conc q=7', B: [0, 2, 7, 25, 39, 52, 55, 56], q: 7 },
  { name: 'Singer q=7', B: singerSets[7], q: 7 },
];
console.log('(B) fixtures: (a) isolation vs (b) bulk capacity (H=floor(v/4), h=floor(sqrt q))');
console.log('  fixture | P_B(H) S_s C_s A_s | iso nonIso<=2(h-1) | injected | bulk>=h | cap[h,H/2] | stripPairs L/R');
for (const fx of fixtures) {
  const q = fx.q, v = q * q + q + 1, B = fx.B;
  assert(isSidon(B), fx.name + ' Sidon');
  assert(B.length === q + 1, fx.name + ' size');
  const H = Math.floor(v / 4), h = Math.floor(Math.sqrt(q));
  const cl = classifyQ(B, v);
  let Ss = 0, Cs = 0;
  for (const [d, c] of cl.cls) {
    if (d >= H) continue;
    if (c === 'shared') Ss++;
    if (c === 'B' || c === 'C') Cs++;
  }
  const isoRes = isolationAt(B, v, H, h, cl);
  const { Z, P } = countZP(B, v);
  assert(Z === P, fx.name + ' Z=P at matched modulus');
  const bulk = countPAtOrAbove(B, v, h);
  const injected = isoRes.injected.size;
  // exact finite variance cap on [h, floor(H/2)]
  const W2 = Math.floor(H / 2);
  let nCap = 0;
  for (let d = h; d <= W2; d++) if (cl.r.get(d) === 2) nCap++;
  const defH = defectH(B, v, H), ZH = countZBelow(B, v, H);
  assert(nCap * (H - W2) <= defH + h * H + H * ZH,
    `${fx.name}: variance cap ${nCap}*(H-W2) <= Defect_H + hH + H Z(H)`);
  const cap = Math.floor((defH + h * H + H * ZH) / (H - W2));
  // strip-pair capacity: pairs inside each end strip [0,H), (v-H,v)
  const kL = B.filter(x => x < H).length, kR = B.filter(x => x > v - H).length;
  const stripPairs = `${C2(kL)}/${C2(kR)}`;
  // SEAM-PAIR CAP (tightest (b) bound, §F): a short case-A quadruple has
  // outer pair {l,r} with r-l = v-d > v-H, i.e. a seam pair (l in [0,H),
  // r in (v-H,v)); the map quadruple -> outer pair is injective (the
  // inner pair realizing d = v-(r-l) is unique by Sidon). Hence
  // A_s <= kL*kR, and the injected partners (one case-B/C class per
  // short-middle quadruple) number <= kL*kR as well. Asymptotically
  // kL*kR = (1/2+o(1))q vs injected (1/4-o(1))q: fails by a factor 2.
  assert(isoRes.As <= kL * kR, `${fx.name}: seam-pair cap A_s <= kL*kR`);
  const seamRatio = injected > 0 ? (kL * kR / injected).toFixed(2) : '-';
  // cluster-length check: internal strip differences <= l-1, l = joined extent
  const leftExt = Math.max(...B.filter(x => x < H)) + 1;
  const rightExt = v - Math.min(...B.filter(x => x > v - H));
  const ell = leftExt + rightExt;
  assert(C2(kL) + C2(kR) <= ell - 1, `${fx.name}: strip internal diffs <= l-1`);
  console.log(`  ${fx.name} | ${isoRes.As + Cs + Ss} ${Ss} ${Cs} ${isoRes.As} | ${isoRes.iso} ${isoRes.nonIso}<=${2 * (h - 1)} | ${injected} | ${bulk} | ${nCap}<=${cap} | ${stripPairs} (l=${ell}, l/q=${(ell / q).toFixed(2)}) | seamCap ${kL * kR} ratio ${seamRatio}`);
}

// =====================================================================
// (C) Larger-q endpoint-concentrated sets by biased greedy search.
//     Strips [0, floor(q/2)] and [v-1-floor(q/2), v-1] are filled first
//     (target ceil(sqrt(q/2)) marks each: the (1/sqrt2)sqrt(q) profile),
//     then the middle is filled greedily to size q+1. H = floor(q ln q)
//     (regime: l = o(H), H = o(q^{3/2})), h = floor(sqrt q).
// =====================================================================
// ---------- concentrated search: strip-first scan-greedy + swap repair ----------
// Scan-greedy: one shuffled pass over positions (strip positions first),
// adding a mark whenever it keeps the set Sidon. At q = 11..16 this
// reaches size q+1 in ~half the scans; the repair below fixes the rest
// by (remove 1 middle mark, add up to 2) moves. The earlier random-retry
// greedy spun on its guard and found 0/5 at q=11 in 3000 tries; the
// scan + repair finds 5/5 quickly (probe /tmp/dt-probe2.mjs).
function shuffleArr(arr, rnd) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(rnd() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr;
}
function scanGreedyConcentrated(v, q, rnd) {
  // Construction strips of half-width L = q (NOT q/2): two strips of k
  // marks need 2*C(k,2) distinct internal differences in [1, L], so
  // L must exceed 2*C(k,2); L = q/2 fails this at k = 3 (6 > 5 at q=11),
  // which is why the first version found (2,3)/(3,2) but never (3,3).
  const m = q + 1, L = q;
  const inStrip = x => x <= L || x >= v - 1 - L;
  const order = shuffleArr([...Array(v).keys()], rnd);
  order.sort((a, b) => (inStrip(a) ? 0 : 1) - (inStrip(b) ? 0 : 1));
  const B = [], diffs = new Set();
  const tryAdd = (x) => {
    const nd = [];
    for (const b of B) {
      const d = Math.abs(x - b);
      if (diffs.has(d)) return false;
      nd.push(d);
    }
    if (new Set(nd).size !== nd.length) return false;
    B.push(x); nd.forEach(d => diffs.add(d));
    return true;
  };
  for (const x of order) {
    if (B.length >= m) break;
    tryAdd(x);
  }
  return B.sort((a, b) => a - b);
}
function repairToSize(v, target, B0, rnd, steps) {
  let B = [...B0];
  const diffsOf = (S) => {
    const s = new Set();
    for (let i = 0; i < S.length; i++) for (let j = i + 1; j < S.length; j++) {
      const d = Math.abs(S[j] - S[i]);
      if (s.has(d)) return null;
      s.add(d);
    }
    return s;
  };
  const fits2 = (S, x, diffs) => {
    const nd = new Set();
    for (const b of S) {
      const d = Math.abs(x - b);
      if (diffs.has(d) || nd.has(d)) return false;
      nd.add(d);
    }
    return true;
  };
  for (let st = 0; st < steps && B.length < target; st++) {
    let diffs = diffsOf(B);
    const cands = shuffleArr([...Array(v).keys()].filter(x => !B.includes(x)), rnd);
    let added = false;
    for (const x of cands) {
      if (fits2(B, x, diffs)) { B.push(x); diffs = diffsOf(B); added = true; break; }
    }
    if (added) continue;
    const mid = B.filter(x => x > v * 0.2 && x < v * 0.8);
    if (!mid.length) break;
    const y = mid[Math.floor(rnd() * mid.length)];
    B = B.filter(z => z !== y); diffs = diffsOf(B);
    let n = 0;
    for (const x of shuffleArr([...Array(v).keys()].filter(z => !B.includes(z)), rnd)) {
      if (n >= 2) break;
      if (fits2(B, x, diffs)) { B.push(x); diffs = diffsOf(B); n++; }
    }
    if (n === 0 && fits2(B, y, diffs)) B.push(y);
  }
  return B.sort((a, b) => a - b);
}
function greedyConcentrated(v, q, rnd) {
  const m = q + 1, L = q;
  const perStrip = Math.ceil(Math.sqrt(q / 2));
  let B = scanGreedyConcentrated(v, q, rnd);
  if (B.length < m) B = repairToSize(v, m, B, rnd, 400);
  if (B.length < m) return null;
  assert(isSidon(B), 'concentrated search produced non-Sidon set');
  const kL = B.filter(x => x <= L).length, kR = B.filter(x => x >= v - 1 - L).length;
  if (kL < perStrip || kR < perStrip) return null;
  return B;
}
console.log('(C) larger-q concentrated sets (biased greedy, 5 per q; H=floor(q ln q), h=floor(sqrt q))');
console.log('  q | B (strips kL/kR) | P_B(H) A_s iso | injected | bulk>=h | cap[h,H/2] | stripPairs L/R | bulk/injected cap/injected');
for (const q of [11, 13, 16]) {
  const v = q * q + q + 1;
  const H = Math.floor(q * Math.log(q)), h = Math.floor(Math.sqrt(q));
  let kept = 0, tries = 0;
  let minBulkRatio = Infinity, minCapRatio = Infinity;
  while (kept < 5 && tries < 200) {
    tries++;
    const rnd = mulberry32(100003 * q + 7919 * tries);
    const B = greedyConcentrated(v, q, rnd);
    if (!B) continue;
    const cl = classifyQ(B, v);
    let Ss = 0, Cs = 0;
    for (const [d, c] of cl.cls) {
      if (d >= H) continue;
      if (c === 'shared') Ss++;
      if (c === 'B' || c === 'C') Cs++;
    }
    const isoRes = isolationAt(B, v, H, h, cl);
    const { Z, P } = countZP(B, v);
    assert(Z === P, `conc q=${q}: Z=P`);
    // dichotomy identity, exact
    let AgeH = 0;
    for (const [d, c] of cl.cls)
      if (c === 'A' && d < H && cl.partner.get(d) >= H) AgeH++;
    assert(isoRes.As === Cs + AgeH, `conc q=${q}: A_s = C_s + A>=H`);
    assert(2 * Cs + AgeH + Ss === isoRes.As + Cs + Ss, `conc q=${q}: dichotomy`);
    const bulk = countPAtOrAbove(B, v, h);
    const injected = isoRes.injected.size;
    const W2 = Math.floor(H / 2);
    let nCap = 0;
    for (let d = h; d <= W2; d++) if (cl.r.get(d) === 2) nCap++;
    const defH = defectH(B, v, H), ZH = countZBelow(B, v, H);
    assert(nCap * (H - W2) <= defH + h * H + H * ZH, `conc q=${q}: variance cap`);
    const cap = Math.floor((defH + h * H + H * ZH) / (H - W2));
    const kL = B.filter(x => x < H).length, kR = B.filter(x => x > v - H).length;
    // seam-pair cap (§F): A_s <= kL*kR, injected <= A_s.
    assert(isoRes.As <= kL * kR, `conc q=${q}: seam-pair cap A_s <= kL*kR`);
    const seamRatio = injected > 0 ? (kL * kR / injected).toFixed(2) : '-';
    const leftExt = Math.max(...B.filter(x => x < H)) + 1;
    const rightExt = v - Math.min(...B.filter(x => x > v - H));
    const ell = leftExt + rightExt;
    assert(C2(kL) + C2(kR) <= ell - 1, `conc q=${q}: strip internal diffs <= l-1`);
    const bulkRatio = injected > 0 ? bulk / injected : Infinity;
    const capRatio = injected > 0 ? cap / injected : Infinity;
    minBulkRatio = Math.min(minBulkRatio, bulkRatio);
    minCapRatio = Math.min(minCapRatio, capRatio);
    console.log(`  ${q} | [${B.join(',')}] (${kL}/${kR}, l=${ell}) | ${isoRes.As + Cs + Ss} ${isoRes.As} ${isoRes.iso} | ${injected} | ${bulk} | ${nCap}<=${cap} | ${C2(kL)}/${C2(kR)} | ${bulkRatio.toFixed(2)} ${capRatio.toFixed(2)} | seam ${kL * kR} ratio ${seamRatio}`);
    kept++;
  }
  assert(kept === 5, `conc q=${q}: only ${kept}/5 sets found in ${tries} tries`);
  console.log(`  q=${q}: min bulk/injected = ${minBulkRatio.toFixed(2)}, min cap/injected = ${minCapRatio.toFixed(2)} over 5 sets (${tries} tries)`);
}

// =====================================================================
// (D) Variance upper-bound components, exact, on all fixtures + §C sets
//     (recomputed here on the fixtures; §C sets already checked the cap
//     inequality inline). Components:
//       (i)  sum_c X_c^2 = mH + 2 sum_{d<H} (H-d) r_B(d)  [CYCLIC-DEFECTS §3]
//       (ii) variance identity, v^2-scaled (matched modulus)
//       (iii) Defect_H <= (H^2-H)/2  (exact upper bound from r_B(d) <= 2)
// =====================================================================
console.log('(D) variance upper-bound components (exact, matched modulus)');
let nD = 0;
for (const fx of fixtures) {
  const q = fx.q, v = q * q + q + 1, B = fx.B, m = B.length;
  const H = Math.floor(v / 4);
  assert(varianceLHS(B, v, H) === varianceRHS(B, v, H), `${fx.name}: variance identity`);
  // (i) via defectH: sum X_c^2 = mH + 2 sum (H-d) r(d); check through Defect_H
  const { r } = defectData(B, v);
  let sumR = 0;
  for (let d = 1; d < H; d++) sumR += (H - d) * r.get(d);
  const sumX2 = m * H + 2 * sumR;
  // sumX2 = varianceLHS/v^2 + m^2 H^2 / v  (v-scaled check)
  assert(v * v * sumX2 === varianceLHS(B, v, H) + m * m * H * H * v,
    `${fx.name}: sum X_c^2 identity`);
  assert(sumR <= H * (H - 1), `${fx.name}: sum (H-d) r(d) <= H(H-1)`);
  const defH = defectH(B, v, H);
  assert(2 * defH <= H * (H - 1), `${fx.name}: Defect_H <= (H^2-H)/2`);
  nD++;
}
console.log(`  variance identity + sum-X_c^2 identity + Defect_H <= (H^2-H)/2 exact in ${nD} fixture cases`);

// =====================================================================
// (E) Asymptotic scaling table (float, labelled asymptotic): the (b)
//     failure quantitatively. Injected >= (1/4-o(1))q at h = floor(sqrt q);
//     variance cap (1+o(1))H + 2h + o(q) with H = q ln q; strip-pair
//     capacity (1/4+o(1))q per side; trivial cap q^2/4.
// =====================================================================
console.log('(E) asymptotic (b) failure: injected vs caps (H = q ln q, h = sqrt q)');
console.log('  q | injected~(q/4) | varCap~H | cap/injected~4 ln q | strip/side~q/4 | trivial q^2/4');
for (const q of [100, 1e4, 1e6]) {
  const H = q * Math.log(q), h = Math.sqrt(q);
  const injected = q / 4, varCap = H + 2 * h;
  console.log(`  ${q} | ${injected} | ${varCap.toFixed(0)} | ${(varCap / injected).toFixed(1)} | ${(q / 4).toFixed(0)} | ${(q * q / 4).toExponential(1)}`);
}
// Pinned HZ certificate values (m=128/L6/R8, erdos-30 @ 7a6e76d5), float check.
{
  const a = 1.3225455746939083, b = 0.6721449458657326;
  const gamma = Math.sqrt(a * b), gap = gamma - 2 * Math.sqrt(2) / 3;
  const rho = Math.sqrt(2 * b / a);
  console.log(`(E-pinned) HZ cert: gamma=${gamma.toFixed(15)} (pinned 0.942837379248193), gap=${gap.toExponential(6)} (pinned 2.83377e-05), rho=${rho.toFixed(15)} (pinned 1.0081871160876235)`);
  assert(Math.abs(gamma - 0.942837379248193) < 1e-12, 'pinned gamma');
  assert(Math.abs(gap - 2.83377e-05) < 1e-9, 'pinned gap');
  assert(Math.abs(rho - 1.0081871160876235) < 1e-12, 'pinned rho');
}

// =====================================================================
// (F) Seam-pair cap, exact statement (see §B/§C inline checks):
//     A_s <= kL*kR with kL = |B ∩ [0,H)|, kR = |B ∩ (v-H,v)|.
//     Asymptotically kL*kR = (1/2+o(1))q (each strip (1/sqrt2+o(1))sqrt q
//     marks: cluster profile + PR #40 §5(iii)), while the injection
//     supplies (1/4-o(1))q partners: the tightest structural cap fails
//     by exactly a factor 2. The finite ratios above are larger (the
//     H-strips also hold middle marks at finite q).
// =====================================================================
console.log('(F) seam-pair cap: A_s <= kL*kR checked exact in §B/§C; asymptotic ratio (kL*kR)/injected -> (q/2)/(q/4) = 2');
console.log('ALL CHECKS PASSED');
