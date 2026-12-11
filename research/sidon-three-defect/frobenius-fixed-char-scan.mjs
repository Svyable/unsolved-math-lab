// Fixed-characteristic Frobenius gap scan (Dec 10 correction).
//
// CORRECTION: the PR #38 report's gap scan mixed characteristics (q = 2..13
// primes, and the Frobenius ladder mixed p=2 rows q=2,4,8,16 with p=3,5,7
// rows). The Frobenius deficit theorem is FIXED-CHARACTERISTIC (q = p^e,
// p fixed, e -> infinity), so a mixed-prime scan cannot test its
// asymptotic. This script re-does the M_q(s)/sqrt(q) measurement with the
// characteristic fixed: p=2 (q=2,4,8,16,32), p=3 (q=3,9,27), p=5 (q=5,25).
//
// Machinery (GF(p^n) arithmetic, trace Singer construction, perfectness
// check, maxWindowCount) is copied VERBATIM from
// cyclic-defect-replay.mjs (lines 11-12, 26-137, 467-477); only the ladder
// below (which q's, grouped by fixed p) is new. No new scanner logic.
// Run: node research/sidon-three-defect/frobenius-fixed-char-scan.mjs
'use strict';
const assert = (b, m) => { if (!b) throw new Error('FAIL: ' + m); };
const gcd = (a, b) => b ? gcd(b, a % b) : a;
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

// ---------- fixed-characteristic gap scan (Dec 10 correction) ----------
// M_q(s) = sup over units u and cyclic arcs of span s of |uD cap I|.
// Reported per (p, f) with q = p^f, at s = q, s = floor(q^(5/4)), and
// s = floor(q^(3/2)) for the averaging-climb context. The Frobenius
// theorem predicts, at FIXED p: M_q(s)/sqrt(q) -> 0 for s <= Cq, and
// M_q(s)/sqrt(q) <= 1/sqrt(2) + o(1) for s = o(q^(5/4)). The question
// is whether ANY trend toward 0 or toward 1/sqrt(2) is visible WITHIN
// a fixed characteristic at computable q. No extrapolation is made.
function supRatio(D, v, s) {
  let sup = 0;
  for (let u = 1; u < v; u++) {
    if (gcd(u, v) !== 1) continue;
    sup = Math.max(sup, maxWindowCount(D.map(x => (x * u) % v), v, s));
  }
  return sup;
}
const PLAN = [
  { p: 2, qs: [2, 4, 8, 16, 32] },
  { p: 3, qs: [3, 9, 27] },
  { p: 5, qs: [5, 25] },
];
console.log('Fixed-characteristic Frobenius gap scan: M_q(s)/sqrt(q), sup over units and arcs');
for (const { p, qs } of PLAN) {
  for (const q of qs) {
    const t0 = Date.now();
    const { v, D, p: pp, s: f } = singerByTrace(q);
    assert(pp === p, `characteristic mismatch q=${q}: p=${pp} != ${p}`);
    assert(D.length === q + 1 && isPerfect(D, v), `trace D not perfect q=${q}`);
    const image = new Set(D.map(x => (p * x) % v));
    assert(image.size === D.length && D.every(x => image.has(x)), `Frobenius mult-by-${p} does not preserve D, q=${q}`);
    const scales = [...new Set([
      q,
      Math.floor(Math.pow(q, 1.25)),
      Math.floor(Math.pow(q, 1.5)),
    ])].filter(s => s >= 1 && s <= v).sort((a, b) => a - b);
    const row = scales.map(s => {
      const sup = supRatio(D, v, s);
      return `s=${s}: sup=${sup} ratio=${(sup / Math.sqrt(q)).toFixed(4)}`;
    }).join(' | ');
    console.log(`  p=${p} f=${f} q=${q} v=${v}: ` + row + `  [${Date.now() - t0} ms]`);
  }
}
console.log('FIXED-CHAR SCAN COMPLETE');
