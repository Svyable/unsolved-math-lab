// Cyclic-defect identities replay — exact integer arithmetic, Node stdlib only.
// Replays Sven's cyclic-defect identities (a)-(d) + inverse-saturation (3a)
// and strict concentration-gap (3b) measurements. No Lean, no commits.
//   (a) Z_B - P_B = (v-1)/2 - C(|B|,2) on Sidon B; inequality on non-Sidon B.
//   (b) Generalized window variance; exact iff v = m(m-1)+1, else off by
//       H^2[1-(m^2-m+1)/v] (coordinator's correction, verified here).
//   (c) Translation average (1/v) sum_t L_t(h) = h(h+1)/(2v) for perfect D.
//   (d)/(3a) Defect term of endpoint-concentrated Sidon sets vs Singer cores.
//   (3b) sup over cyclic intervals of |D cap I| / sqrt(q) for Singer D.
'use strict';
const assert = (b, m) => { if (!b) throw new Error('FAIL: ' + m); };
const gcd = (a, b) => b ? gcd(b, a % b) : a;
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

// ---------- GF(p^n): polynomials over F_p, coeffs little-endian ----------
function pmod(a, p) { return ((a % p) + p) % p; }
function padd(a, b, p) {
  const n = Math.max(a.length, b.length), r = new Array(n).fill(0);
  for (let i = 0; i < n; i++) r[i] = pmod((a[i] || 0) + (b[i] || 0), p);
  return trim(r);
}
function trim(a) { let n = a.length; while (n > 1 && a[n - 1] === 0) n--; return a.slice(0, n); }
function pdeg(a) { a = trim(a); return (a.length === 1 && a[0] === 0) ? -1 : a.length - 1; }
function pmul(a, b, p) {
  const r = new Array(a.length + b.length - 1).fill(0);
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++)
    r[i + j] = pmod(r[i + j] + a[i] * b[j], p);
  return trim(r);
}
function pdivmod(a, b, p) {
  let r = trim(a.slice()), db = pdeg(b);
  const invLead = modInv(b[db], p);
  const q = new Array(Math.max(0, pdeg(r) - db + 1)).fill(0);
  while (pdeg(r) >= db) {
    const d = pdeg(r) - db, c = pmod(r[pdeg(r)] * invLead, p);
    q[d] = c;
    for (let i = 0; i <= db; i++) r[i + d] = pmod(r[i + d] - c * b[i], p);
    r = trim(r);
  }
  return [trim(q), r];
}
function pmodPoly(a, f, p) { return pdivmod(a, f, p)[1]; }
function pgcd(a, b, p) {
  a = trim(a); b = trim(b);
  while (pdeg(b) >= 0) { const r = pdivmod(a, b, p)[1]; a = b; b = r; }
  if (pdeg(a) >= 0) { const inv = modInv(a[pdeg(a)], p); a = a.map(x => pmod(x * inv, p)); }
  return a;
}
function modInv(a, p) { a = pmod(a, p); for (let x = 1; x < p; x++) if ((a * x) % p === 1) return x; throw new Error('no inv'); }
function ppowmod(base, exp, f, p) {
  let r = [1], b = trim(base);
  while (exp > 0) { if (exp & 1) r = pmodPoly(pmul(r, b, p), f, p); b = pmodPoly(pmul(b, b, p), f, p); exp >>= 1; }
  return r;
}
function primeFactors(n) {
  const f = []; let d = 2;
  while (d * d <= n) { if (n % d === 0) { f.push(d); while (n % d === 0) n /= d; } d++; }
  if (n > 1) f.push(n);
  return f;
}
// Find monic irreducible degree-n poly over F_p with x primitive (order p^n-1).
function findPrimPoly(p, n) {
  const total = Math.pow(p, n);
  const x = [0, 1];
  for (let code = 0; code < total; code++) {
    const f = new Array(n + 1).fill(0);
    let c = code;
    for (let i = 0; i < n; i++) { f[i] = c % p; c = Math.floor(c / p); }
    f[n] = 1;
    // Rabin irreducibility: x^(p^n) = x mod f; gcd(x^(p^(n/l)) - x, f) = 1
    if (JSON.stringify(ppowmod(x, Math.pow(p, n), f, p)) !== JSON.stringify(x)) continue;
    let irred = true;
    for (const l of primeFactors(n)) {
      const t = ppowmod(x, Math.pow(p, n / l), f, p);
      const diff = padd(t, [0, p - 1], p); // x^(p^(n/l)) - x
      if (pdeg(pgcd(diff, f, p)) > 0) { irred = false; break; }
    }
    if (!irred) continue;
    // x primitive? order p^n - 1
    const ord = Math.pow(p, n) - 1;
    let prim = true;
    for (const l of primeFactors(ord)) {
      if (JSON.stringify(ppowmod(x, ord / l, f, p)) === JSON.stringify([1])) { prim = false; break; }
    }
    if (prim) return f;
  }
  throw new Error('no primitive poly for p=' + p + ' n=' + n);
}
// GF(p^n) element ops given modulus f
function gfMul(a, b, f, p) { return pmodPoly(pmul(a, b, p), f, p); }
function gfPow(a, e, f, p) {
  let r = [1], b = trim(a);
  while (e > 0) { if (e & 1) r = gfMul(r, b, f, p); b = gfMul(b, b, f, p); e >>= 1; }
  return r;
}
function gfEq(a, b) { return JSON.stringify(trim(a)) === JSON.stringify(trim(b)); }
function gfIsZero(a) { return trim(a).every(x => x === 0); }

// Singer perfect difference set via trace on GF(q^3), q = p^s.
// D = { i in [0,v) : Tr_{GF(q^3)/GF(q)}(alpha^i) = 0 }, alpha primitive.
function singerByTrace(q) {
  // find prime power decomposition q = p^s
  let p = 0, s = 0;
  for (let cand = 2; cand <= q; cand++) {
    let t = q, e = 0;
    while (t % cand === 0) { t /= cand; e++; }
    if (t === 1 && e > 0) { p = cand; s = e; break; }
  }
  assert(p > 0, 'q not a prime power: ' + q);
  const n = 3 * s;
  const f = findPrimPoly(p, n);
  const alpha = [0, 1];
  const v = q * q + q + 1;
  const qs = Math.pow(p, s), q2s = Math.pow(p, 2 * s);
  const D = [];
  for (let i = 0; i < v; i++) {
    const ai = gfPow(alpha, i, f, p);
    const tr = padd(padd(ai, gfPow(ai, qs, f, p), p), gfPow(ai, q2s, f, p), p);
    if (gfIsZero(tr)) D.push(i);
  }
  return { q, v, D, p, s, poly: f };
}
function isPerfect(D, v) {
  const diffs = new Set();
  for (const a of D) for (const b of D) if (a !== b) diffs.add((a - b + v) % v);
  return D.length * (D.length - 1) === v - 1 && diffs.size === v - 1 && !diffs.has(0);
}
function isSidonInt(B) { // integer Sidon: distinct positive differences
  const s = new Set();
  const A = [...B].sort((a, b) => a - b);
  for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) {
    const d = A[j] - A[i];
    if (s.has(d)) return false;
    s.add(d);
  }
  return true;
}

// ---------- fixtures ----------
const FIXTURES = { // from task / PR #33 replay
  2: [0, 1, 3], 3: [0, 1, 3, 9], 4: [0, 1, 4, 14, 16],
  5: [0, 1, 3, 8, 12, 18], 7: [0, 1, 3, 13, 32, 36, 43, 52],
  8: [1, 2, 4, 8, 16, 32, 64, 55, 37],
};
function affineEq(A, B, v) { // A,B same size; is B an affine image of A?
  const Bs = new Set(B);
  for (let u = 1; u < v; u++) {
    if (gcd(u, v) !== 1) continue;
    for (let c = 0; c < v; c++) {
      let ok = true;
      for (const a of A) if (!Bs.has((u * a + c) % v)) { ok = false; break; }
      if (ok) return true;
    }
  }
  return false;
}
const SINGER = {}; // q -> {v, D}
for (const q of [2, 3, 4, 5, 7, 8, 9, 11, 13]) {
  const { v, D } = singerByTrace(q);
  assert(D.length === q + 1, `trace D size q=${q}: ${D.length} != ${q + 1}`);
  assert(isPerfect(D, v), `trace D not perfect q=${q}`);
  if (FIXTURES[q]) assert(affineEq(FIXTURES[q], D, v), `trace D != fixture q=${q}`);
  SINGER[q] = { v, D };
}
console.log('trace construction: q=2..13 perfect, fixtures q=2,3,4,5,7,8 matched up to affine image');

// ---------- defect classes ----------
// r_B(d) = 1_{d in B-B} + 1_{v-d in B-B} for 1<=d<=(v-1)/2, where B-B is the
// set of POSITIVE INTEGER differences {b-a : b>a in B}. (With modular
// differences r(d) would be 0 or 2 always, since B-B is symmetric; the
// integer-difference reading is the one with Perfect classes r=1.)
function defectClasses(B, v) {
  const Bset = new Set(B);
  const diffs = new Set();
  const A = [...B].sort((a, b) => a - b);
  for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) diffs.add(A[j] - A[i]);
  let Z = 0, P = 0;
  const r = new Array(Math.floor((v - 1) / 2) + 1).fill(0);
  for (let d = 1; d <= (v - 1) / 2; d++) {
    const rd = (diffs.has(d) ? 1 : 0) + (diffs.has(v - d) ? 1 : 0);
    r[d] = rd;
    if (rd === 0) Z++;
    if (rd === 2) P++;
  }
  return { r, Z, P, nPairs: C2(B.length) };
}
// (a) counting identity
function checkA(B, v, label, counts) {
  const { Z, P } = defectClasses(B, v);
  const m = B.length;
  const lhs = Z - P, rhs = (v - 1) / 2 - C2(m);
  if (isSidonInt(B)) {
    assert(lhs === rhs, `(a) Sidon identity fails ${label}: ${lhs} != ${rhs}`);
    counts.aSidon++;
  } else {
    assert(lhs >= rhs, `(a) non-Sidon inequality fails ${label}: ${lhs} < ${rhs}`);
    counts.aNonSidon++;
    if (lhs === rhs) counts.aNonSidonEq++; else counts.aNonSidonStrict++;
  }
  return { Z, P };
}
function randomSidonSubset(v, targetSize, rng) {
  // greedy random Sidon set in [0,v-1] of size up to targetSize
  const A = [], diffs = new Set();
  const order = [...Array(v).keys()];
  for (let i = order.length - 1; i > 0; i--) { const j = Math.floor(rng() * (i + 1));[order[i], order[j]] = [order[j], order[i]]; }
  for (const x of order) {
    if (A.length >= targetSize) break;
    const newDiffs = new Set();
    let ok = true;
    for (const a of A) {
      const d = Math.abs(x - a);
      if (d === 0 || diffs.has(d) || newDiffs.has(d)) { ok = false; break; }
      newDiffs.add(d);
    }
    if (ok) { for (const d of newDiffs) diffs.add(d); A.push(x); }
  }
  return A;
}
function randomSubset(v, size, rng) {
  const order = [...Array(v).keys()];
  for (let i = order.length - 1; i > 0; i--) { const j = Math.floor(rng() * (i + 1));[order[i], order[j]] = [order[j], order[i]]; }
  return order.slice(0, size).sort((a, b) => a - b);
}
const counts = { aSidon: 0, aNonSidon: 0, aNonSidonEq: 0, aNonSidonStrict: 0, bMatched: 0, bUnmatched: 0, cCases: 0, cAvgExact: 0 };
{
  const rng = mulberry32(20261210);
  // (a) Singer cores + affine images
  for (const q of [2, 3, 4, 5, 7, 8, 9, 11, 13]) {
    const { v, D } = SINGER[q];
    checkA(D, v, `Singer q=${q}`, counts);
    for (let k = 0; k < 5; k++) {
      const u = 1 + Math.floor(rng() * (v - 1));
      if (gcd(u, v) !== 1) continue;
      const c = Math.floor(rng() * v);
      checkA(D.map(x => (u * x + c) % v), v, `Singer-affine q=${q}`, counts);
    }
    // random Sidon subsets at the matched modulus, various sizes
    for (let k = 0; k < 12; k++) {
      const t = 2 + Math.floor(rng() * (q + 1));
      checkA(randomSidonSubset(v, t, rng), v, `randSidon q=${q}`, counts);
    }
    // random Sidon subsets at UNMATCHED moduli (same size, different v)
    for (const vv of [v + 2, v + 6, 2 * v + 1]) {
      for (let k = 0; k < 6; k++) checkA(randomSidonSubset(vv, q + 1, rng), vv, `randSidon-unmatched v=${vv}`, counts);
    }
    // non-Sidon random subsets at matched and unmatched v
    for (const vv of [v, v + 4]) {
      for (let k = 0; k < 10; k++) checkA(randomSubset(vv, 2 + Math.floor(rng() * (q + 2)), rng), vv, `randSubset v=${vv}`, counts);
    }
  }
  console.log('(a) counting identity: Sidon exact =', counts.aSidon,
    '; non-Sidon checked =', counts.aNonSidon, '(equality:', counts.aNonSidonEq, ', strict >:', counts.aNonSidonStrict, ')');
}

// ---------- (b) generalized window variance ----------
// X_c = |B cap [c,c+H-1]| cyclically. Actual variance (exact rational, x v):
//   v * Var = sum_c (v*X_c - mH)^2 / v ... use integer form:
//   sum_c (X_c - mH/v)^2 = [ sum_c (v X_c - mH)^2 ] / v^2.
// Stated RHS = (m-1)H(1-H/v) + 2 sum_{d<H} (H-d)(r(d)-1).
// General form: Var = mH + 2 sum_{d<H}(H-d) r(d) - m^2 H^2 / v  (Sidon B).
// Correction: Var - stated = H^2 [1 - (m^2-m+1)/v].
function windowVar(B, v, H) {
  const m = B.length, inB = new Array(v).fill(0);
  for (const x of B) inB[x] = 1;
  let s = 0;
  for (let c = 0; c < v; c++) { let X = 0; for (let i = 0; i < H; i++) X += inB[(c + i) % v]; s += (v * X - m * H) ** 2; }
  return s; // = v^2 * Var
}
function statedRHS(B, v, H) {
  const m = B.length, { r } = defectClasses(B, v);
  let defect = 0;
  for (let d = 1; d < H; d++) defect += (H - d) * (r[d] - 1);
  // returns v^2 * stated = v^2*(m-1)H(1-H/v) + 2 v^2 defect
  return v * (m - 1) * H * (v - H) + 2 * v * v * defect;
}
function checkB(B, v, H, label) {
  const m = B.length;
  const actual = windowVar(B, v, H);
  const stated = statedRHS(B, v, H);
  const matched = (v === m * (m - 1) + 1);
  if (matched) {
    assert(actual === stated, `(b) matched identity fails ${label} H=${H}: ${actual} != ${stated}`);
    counts.bMatched++;
  } else {
    const corr = v * H * H * (v - (m * m - m + 1)); // v^2 * H^2[1-(m^2-m+1)/v]
    if (actual - stated !== corr) console.log('DEBUG failing B={' + [...B].sort((a, b) => a - b).join(',') + '} v=' + v + ' m=' + m + ' H=' + H + ' sidon=' + isSidonInt(B));
    assert(actual - stated === corr, `(b) unmatched correction fails ${label} H=${H}: diff ${actual - stated} != ${corr}`);
    counts.bUnmatched++;
  }
}
{
  const rng = mulberry32(777);
  for (const q of [2, 3, 4, 5, 7, 8, 9, 11, 13]) {
    const { v, D } = SINGER[q];
    const m = q + 1;
    const Hs = [2, 3, Math.floor(m / 2) + 1, m, Math.floor(Math.pow(m, 1.25)), Math.floor(Math.pow(m, 1.5) / 2)].filter(h => h >= 2 && h <= (v - 1) / 2);
    for (const H of [...new Set(Hs)]) checkB(D, v, H, `Singer q=${q}`);
    // random Sidon sets at matched modulus (sizes m and smaller)
    for (let k = 0; k < 8; k++) {
      const B = randomSidonSubset(v, 2 + Math.floor(rng() * (q + 1)), rng);
      const mm = B.length;
      if (mm < 2) continue;
      const HH = [2, 3, mm, Math.floor(Math.pow(mm, 1.25))].filter(h => h >= 2 && h <= (v - 1) / 2);
      for (const H of [...new Set(HH)]) checkB(B, v, H, `randSidon q=${q} |B|=${mm}`);
    }
    // unmatched moduli: same B sizes, shifted v
    for (const vv of [v + 2, v + 6, 2 * v + 1]) {
      for (let k = 0; k < 5; k++) {
        const B = randomSidonSubset(vv, q + 1, rng);
        if (B.length < 2) continue;
        for (const H of [2, 3, 5, Math.floor(Math.sqrt(vv))].filter(h => h <= (vv - 1) / 2)) checkB(B, vv, H, `unmatched v=${vv}`);
      }
    }
  }
  console.log('(b) window variance: matched exact =', counts.bMatched, '; unmatched correction verified =', counts.bUnmatched);
}

// ---------- (c) translation average ----------
// B_t = D+t read as integers in [0,v-1]; L_t(h) = #{1<=d<=h : d not an
// integer difference of B_t}. Claim: sum_t L_t(h) = h(h+1)/2 exactly.
function translationAverage(D, v, h) {
  let sum = 0, minT = Infinity, minTnz = Infinity, argmin = -1;
  for (let t = 0; t < v; t++) {
    const Bt = D.map(x => (x + t) % v);
    const diffs = new Set();
    for (let i = 0; i < Bt.length; i++) for (let j = i + 1; j < Bt.length; j++) diffs.add(Math.abs(Bt[j] - Bt[i]));
    let L = 0;
    for (let d = 1; d <= h; d++) if (!diffs.has(d)) L++;
    sum += L;
    if (L < minT) { minT = L; argmin = t; }
    if (t !== 0 && L < minTnz) minTnz = L;
  }
  return { sum, minT, minTnz, argmin };
}
{
  console.log('(c) translation average: sum_t L_t(h) vs h(h+1)/2');
  for (const q of [2, 3, 4, 5, 7, 8]) {
    const { v, D } = SINGER[q];
    const m = q + 1;
    const hs = [...new Set([1, 2, 3, Math.floor(m / 2), m, Math.floor(2 * m), Math.floor(Math.sqrt(v))])].filter(h => h >= 1 && h < v);
    for (const h of hs) {
      const { sum, minT, minTnz, argmin } = translationAverage(D, v, h);
      assert(sum === h * (h + 1) / 2, `(c) average fails q=${q} h=${h}: ${sum} != ${h * (h + 1) / 2}`);
      counts.cCases++;
      counts.cAvgExact++;
    }
    // O_C(1) check: min over t!=0 of L_t(floor(Cm)) for C=1,2,3
    const row = [];
    for (const C of [1, 2, 3]) {
      const h = Math.floor(C * m);
      const { minT, minTnz } = translationAverage(D, v, h);
      row.push(`C=${C}: h=${h} avg=${(h * (h + 1) / 2 / v).toFixed(3)} min_t=${minT} min_t!=0=${minTnz}`);
    }
    console.log(`  q=${q} v=${v} m=${m}: ` + row.join(' | '));
  }
  console.log(`(c) average identity exact in ${counts.cAvgExact}/${counts.cCases} cases`);
}

// ---------- (d)/(3a) endpoint-concentrated Sidon sets ----------
// Strips L=[0,w), R=(v-w,v-1], w = floor(v^(3/4)/4). Search: randomized greedy
// additions to Singer cores (all affine images sampled) and from empty,
// maximizing total strip occupancy, then defect term at H ladder.
function stripCount(A, v, w) {
  let l = 0, r = 0;
  for (const x of A) { if (x < w) l++; else if (x > v - 1 - w) r++; }
  return { l, r, tot: l + r };
}
function greedyAddStrip(A0, v, w, rng, stripFirst) {
  const A = [...A0], diffs = new Set();
  for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) diffs.add(Math.abs(A[j] - A[i]));
  const inStrip = x => x < w || x > v - 1 - w;
  const order = [...Array(v).keys()];
  for (let i = order.length - 1; i > 0; i--) { const j = Math.floor(rng() * (i + 1));[order[i], order[j]] = [order[j], order[i]]; }
  const sorted = stripFirst ? [...order].sort((a, b) => (inStrip(b) ? 1 : 0) - (inStrip(a) ? 1 : 0)) : order;
  for (const x of sorted) {
    if (A.includes(x)) continue;
    const newDiffs = new Set();
    let ok = true;
    for (const a of A) {
      const d = Math.abs(x - a);
      if (diffs.has(d) || newDiffs.has(d)) { ok = false; break; }
      newDiffs.add(d);
    }
    if (ok) { for (const d of newDiffs) diffs.add(d); A.push(x); }
  }
  return A;
}
function defectTerm(B, v, H) {
  const { r } = defectClasses(B, v);
  let s = 0;
  for (let d = 1; d < H; d++) s += (H - d) * (r[d] - 1);
  return 2 * s; // exact integer
}
const concentrated = {}; // q -> best set found
{
  const rng = mulberry32(424242);
  console.log('(d)/(3a) endpoint-concentrated search: w=floor(v^(3/4)/4), target combined (sqrt2)*sqrt(m)');
  for (const q of [2, 3, 4, 5, 7]) {
    const { v, D } = SINGER[q];
    const m = q + 1, w = Math.max(1, Math.floor(Math.pow(v, 0.75) / 4));
    const target = Math.SQRT2 * Math.sqrt(m);
    let best = null, bestScore = -1;
    const consider = (A) => {
      if (!isSidonInt(A)) return;
      const sc = stripCount(A, v, w);
      const score = sc.tot * 100 + Math.min(sc.l, sc.r); // total first, balance tiebreak
      if (score > bestScore) { bestScore = score; best = { A: [...A].sort((a, b) => a - b), ...sc }; }
    };
    // core alone + affine images, greedy strip additions
    consider(D);
    for (let k = 0; k < 400; k++) {
      const u = 1 + Math.floor(rng() * (v - 1));
      if (gcd(u, v) !== 1) continue;
      const c = Math.floor(rng() * v);
      const Dc = D.map(x => (u * x + c) % v);
      consider(greedyAddStrip(Dc, v, w, rng, true));
    }
    // from empty, strip-biased greedy
    for (let k = 0; k < 400; k++) consider(greedyAddStrip([], v, w, rng, true));
    // core with one random deletion, then strip greedy
    for (let k = 0; k < 200; k++) {
      const Dc = D.filter((_, i) => i !== Math.floor(rng() * D.length));
      consider(greedyAddStrip(Dc, v, w, rng, true));
    }
    concentrated[q] = best;
    const { Z, P } = defectClasses(best.A, v);
    console.log(`  q=${q} v=${v} m=${m} w=${w}: best |A|=${best.A.length} strips L=${best.l} R=${best.r} tot=${best.tot} ` +
      `(target ${(target).toFixed(2)}, ratio ${(best.tot / Math.sqrt(m)).toFixed(3)} vs sqrt2=1.414; per-strip target ${(target / 2).toFixed(2)}) ` +
      `P=${P} Z=${Z} P/m=${(P / best.A.length).toFixed(3)} Z/m=${(Z / best.A.length).toFixed(3)}`);
    console.log(`    A = {${best.A.join(',')}}`);
  }
  // defect-term table at H ladder, concentrated vs core (core defect = 0 exactly)
  console.log('(3a) defect-term/(|B| H): concentrated vs Singer core (core = 0)');
  for (const q of [2, 3, 4, 5, 7]) {
    const { v, D } = SINGER[q];
    const B = concentrated[q].A, mB = B.length;
    const Hs = [...new Set([Math.floor(Math.pow(mB, 1.25)), Math.floor(Math.pow(mB, 4 / 3)), Math.floor(Math.pow(mB, 1.5) / 2)])]
      .filter(h => h > mB && h <= (v - 1) / 2).sort((a, b) => a - b);
    const row = Hs.map(H => {
      const dt = defectTerm(B, v, H);
      const varB = windowVar(B, v, H); // v^2 * Var
      const varCore = windowVar(D, v, H);
      return `H=${H}: defect/(mH)=${(dt / (mB * H)).toFixed(3)} (defect=${dt}) Var/v^2 core=${(varCore / (v * v)).toFixed(2)} conc=${(varB / (v * v)).toFixed(2)}`;
    });
    console.log(`  q=${q}: ` + row.join(' | '));
    for (const H of Hs) {
      const dtCore = defectTerm(D, v, H);
      assert(dtCore === 0, `core defect nonzero q=${q} H=${H}`);
    }
  }
}

// ---------- (3b) strict concentration-gap ----------
// sup over units u and cyclic intervals I, |I| = s, of |uD cap I| / sqrt(q).
function maxWindowCount(D, v, s) {
  const inD = new Array(v).fill(0);
  for (const x of D) inD[x] = 1;
  let best = 0;
  let cur = 0;
  for (let i = 0; i < s; i++) cur += inD[i];
  best = cur;
  for (let c = 1; c < v; c++) { cur += inD[(c + s - 1) % v] - inD[c - 1]; if (cur > best) best = cur; }
  return best;
}
{
  console.log('(3b) strict concentration gap: sup_{u,I:|I|=s} |uD cap I| / sqrt(q)');
  for (const q of [2, 3, 4, 5, 7, 8, 9, 11, 13]) {
    const { v, D } = SINGER[q];
    const ss = [...new Set([
      q,
      Math.floor(Math.pow(q, 1.25)),
      Math.floor(Math.pow(q, 1.5) / Math.log(q)),
    ])].filter(s => s >= 1 && s <= v);
    const row = [];
    for (const s of ss) {
      let sup = 0;
      for (let u = 1; u < v; u++) {
        if (gcd(u, v) !== 1) continue;
        const Du = D.map(x => (x * u) % v);
        sup = Math.max(sup, maxWindowCount(Du, v, s));
      }
      row.push(`s=${s}: sup=${sup} ratio=${(sup / Math.sqrt(q)).toFixed(4)}`);
    }
    console.log(`  q=${q} v=${v}: ` + row.join(' | '));
  }
}
console.log('ALL CHECKS PASSED');
console.log(JSON.stringify(counts));

// ---------- Frobenius: q=16, symmetry, M_q(s) ladder, extension obstruction ----------
// Binary-field fixture for q=16 from frobenius-cluster-deficit.mjs (poly 0x1053),
// cross-checked against the trace construction.
function binaryFixture(e, poly) {
  const q = 2 ** e, v = q * q + q + 1, n = q ** 3 - 1, exp = [1], seen = new Set(exp);
  for (let j = 1; j < n; j++) {
    let x = exp[j - 1] * 2; if (x > n) x ^= poly;
    exp.push(x); seen.add(x);
  }
  const D = Array.from({ length: v }, (_, x) => x).filter(x => (exp[x] ^ exp[(x * q) % n] ^ exp[(x * q * q) % n]) === 0);
  return { q, v, D };
}
{
  const { v, D } = singerByTrace(16);
  assert(D.length === 17 && isPerfect(D, v), 'trace q=16');
  SINGER[16] = { v, D };
  const bf = binaryFixture(4, 0x1053);
  assert(affineEq(bf.D, D, v), 'trace q=16 != binary fixture (up to affine image)');
  console.log('Frobenius: trace q=16 perfect, matches binary fixture up to affine image');
  // Frobenius symmetry: multiplication by p preserves D (firsthand, all q)
  for (const q of [2, 3, 4, 5, 7, 8, 9, 11, 13, 16]) {
    const { v: vv, D: DD } = SINGER[q];
    // recover p: smallest prime divisor power base
    let pp = 0;
    for (let cand = 2; cand <= q; cand++) { let t = q, e = 0; while (t % cand === 0) { t /= cand; e++; } if (t === 1) { pp = cand; break; } }
    const image = new Set(DD.map(x => (pp * x) % vv));
    assert(image.size === DD.length && DD.every(x => image.has(x)), `Frobenius mult-by-${pp} does not preserve D, q=${q}`);
  }
  console.log('Frobenius symmetry: multiplication by p preserves D for q=2,3,4,5,7,8,9,11,13,16');
  // M_q(s)/sqrt(q) ladder
  console.log('Frobenius M_q(s)/sqrt(q) = sup_{u,I:|I|=s} |uD cap I| / sqrt(q)');
  for (const q of [2, 4, 8, 16, 3, 5, 7]) {
    const { v: vv, D: DD } = SINGER[q];
    const ss = [...new Set([
      q,
      Math.floor(Math.pow(q, 1.25)),
      Math.floor(Math.pow(q, 4 / 3)),
      Math.floor(Math.pow(q, 1.5) / Math.log(q)),
      Math.floor(Math.pow(q, 1.5)),
    ])].filter(s => s >= 1 && s <= vv).sort((a, b) => a - b);
    const row = [];
    for (const s of ss) {
      let sup = 0;
      for (let u = 1; u < vv; u++) {
        if (gcd(u, vv) !== 1) continue;
        sup = Math.max(sup, maxWindowCount(DD.map(x => (x * u) % vv), vv, s));
      }
      row.push(`s=${s}: ${sup} (${(sup / Math.sqrt(q)).toFixed(3)})`);
    }
    console.log(`  q=${q} (p=${q === 16 ? 2 : ''}v=${vv}): ` + row.join(' | '));
  }
  // Extension obstruction (pure arithmetic, exact BigInt): for J copies, need a
  // power-of-p t with s/q < t and t^(J-1)*s < q^(3/2), plus room for H with
  // 2*t^(J-1)*s <= H <= q^(3/2)/2. s = floor(q^alpha), alpha in {6/5 (below the
  // J=2 threshold), 5/4 (boundary), 4/3 (above)}. Theory: J=2 feasible iff
  // s << q^(5/4); general J iff s << q^(1+1/(2J)).
  console.log('Extension obstruction (exact BigInt): first feasible q per (p, alpha, J); * = H-margin feasible');
  const ifloorPow = (base, num, den) => { // floor(base^(num/den)) exact via BigInt
    const b = BigInt(base);
    let lo = 0n, hi = 1n;
    while ((hi ** BigInt(den)) * 1n < b ** BigInt(num)) hi *= 2n;
    while (hi - lo > 1n) { const mid = (lo + hi) / 2n; if (mid ** BigInt(den) <= b ** BigInt(num)) lo = mid; else hi = mid; }
    if (hi ** BigInt(den) <= b ** BigInt(num)) return hi; // exact-root case
    return lo;
  };
  for (const p of [2, 3]) {
    for (const [anum, aden] of [[11, 10], [8, 7], [6, 5], [5, 4], [4, 3]]) {
      for (const J of [2, 3, 4]) {
        let firstRaw = null, firstMarg = null;
        const rows = [];
        for (let e = 1; e <= 22; e++) {
          const q = BigInt(p) ** BigInt(e);
          if (q > 4194304n) break;
          const s = ifloorPow(Number(q), anum, aden);
          const q3 = q ** 3n;
          const tList = [];
          for (let k = 0; ; k++) {
            const t = BigInt(p) ** BigInt(k);
            if (t * q > q3) break; // t far beyond any use
            if (t * q <= s) continue; // t <= s/q
            const tpow = t ** BigInt(J - 1);
            if ((tpow * s) ** 2n >= q3) { if (tpow * s > q3) break; else continue; }
            const marg = (4n * tpow * s) ** 2n < q3; // 4*t^(J-1)*s < q^(3/2)
            tList.push(Number(t) + (marg ? '*' : ''));
            if (firstRaw === null) firstRaw = { q: Number(q), t: Number(t) };
            if (marg && firstMarg === null) firstMarg = { q: Number(q), t: Number(t) };
          }
          rows.push(`q=${q}: t in {${tList.join(', ') || 'none'}}`);
        }
        console.log(`  p=${p} alpha=${anum}/${aden} J=${J}: first raw q=${firstRaw ? firstRaw.q + ' (t=' + firstRaw.t + ')' : 'none<=2^22'}, first H-margin q=${firstMarg ? firstMarg.q + ' (t=' + firstMarg.t + ')' : 'none<=2^22'}`);
        for (const r of rows.slice(0, 8)) console.log('    ' + r);
      }
    }
  }
}

// ---------- (d) addendum: constrained |A| = m concentrated sets (Z/P claim) ----------
{
  const rng = mulberry32(9911);
  console.log('(d-addendum) best strip occupancy among Sidon sets with |A| = m exactly');
  for (const q of [2, 3, 4, 5, 7]) {
    const { v, D } = SINGER[q];
    const m = q + 1, w = Math.max(1, Math.floor(Math.pow(v, 0.75) / 4));
    let best = null, bestScore = -1;
    const consider = (A) => {
      if (A.length !== m || !isSidonInt(A)) return;
      const sc = stripCount(A, v, w);
      const score = sc.tot * 100 + Math.min(sc.l, sc.r);
      if (score > bestScore) { bestScore = score; best = { A: [...A].sort((a, b) => a - b), ...sc }; }
    };
    for (let k = 0; k < 1500; k++) {
      const u = 1 + Math.floor(rng() * (v - 1));
      if (gcd(u, v) !== 1) continue;
      const c = Math.floor(rng() * v);
      const Dc = D.map(x => (u * x + c) % v);
      // greedy strip additions, then trim to size m by dropping non-strip points first
      let A = greedyAddStrip(Dc, v, w, rng, true);
      const inStrip = x => x < w || x > v - 1 - w;
      A = [...A].sort((a, b) => (inStrip(b) ? 1 : 0) - (inStrip(a) ? 1 : 0)).slice(0, m);
      consider(A);
      consider(Dc);
    }
    for (let k = 0; k < 1500; k++) {
      let A = greedyAddStrip([], v, w, rng, true);
      const inStrip = x => x < w || x > v - 1 - w;
      A = [...A].sort((a, b) => (inStrip(b) ? 1 : 0) - (inStrip(a) ? 1 : 0)).slice(0, m);
      consider(A);
    }
    if (best) {
      const { Z, P } = defectClasses(best.A, v);
      const Hs = [...new Set([Math.floor(Math.pow(m, 1.25)), Math.floor(Math.pow(m, 4 / 3)), Math.floor(Math.pow(m, 1.5) / 2)])]
        .filter(h => h > m && h <= (v - 1) / 2).sort((a, b) => a - b);
      const dtRow = Hs.map(H => `H=${H}: defect/(mH)=${(defectTerm(best.A, v, H) / (m * H)).toFixed(3)}`).join(' | ');
      console.log(`  q=${q} v=${v} m=${m} w=${w}: |A|=${best.A.length} L=${best.l} R=${best.r} tot=${best.tot} ` +
        `(ratio ${(best.tot / Math.sqrt(m)).toFixed(3)}) P=${P} Z=${Z} P/m=${(P / m).toFixed(3)} Z/m=${(Z / m).toFixed(3)}` +
        (dtRow ? ' | ' + dtRow : ' | (no H in (m, m^1.5/2])'));
      console.log(`    A = {${best.A.join(',')}}`);
    } else console.log(`  q=${q}: no |A|=m set found`);
  }
}
