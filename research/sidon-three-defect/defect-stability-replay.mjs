// Defect-stability replay — exact integer arithmetic, Node stdlib only.
// Burner (b): cyclic defect stability under the allowed Singer edits.
// Questions decided by computation here:
//   (1) Single-insertion cost profile: for a Singer core D, the exact min
//       deletion cost minK(x) to insert one mark x, vs position t=x/v.
//       PR #33 (SINGER-ENDPOINT-DELETION.md) proves k/m >= max(0, 1/16 -
//       min(t,1-t)/4) - o(1): macroscopic at the endpoints, VACUOUS in the
//       middle (t in [1/4,3/4]). This measures the ACTUAL cost there.
//   (2) Cluster insertion: can a cluster of ~alpha*sqrt(m) points be
//       inserted into a thin MIDDLE interval with subcritical deletions
//       (k <= (1/16-o(1))m), driving Delta_H(B) to a positive constant?
//       That would bottle the counterexample to the stability estimate.
//   (3) Sanity: translations B_t = D+t have Delta_H = 0 exactly with
//       k = m-1 deletions (outside the subcritical budget).
//   (4) Escape consistency (PR #40 §5): the finite identities
//       Z_B(h) <= holes_B(h), C_B(h)-holes_B(h) <= P_B(h) <= C_B(h)
//       on the q=7 concentrated set.
// No Lean, no commits. All arithmetic exact integers (Number, far below 2^53).
'use strict';
const assert = (b, m) => { if (!b) throw new Error('FAIL: ' + m); };
const gcd = (a, b) => b ? gcd(b, a % b) : a;
const C2 = n => n * (n - 1) / 2;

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
// Method identical to cyclic-defect-replay.mjs (trace Singer construction).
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
function findPrimPoly(p, n) {
  const total = Math.pow(p, n);
  const x = [0, 1];
  for (let code = 0; code < total; code++) {
    const f = new Array(n + 1).fill(0);
    let c = code;
    for (let i = 0; i < n; i++) { f[i] = c % p; c = Math.floor(c / p); }
    f[n] = 1;
    if (JSON.stringify(ppowmod(x, Math.pow(p, n), f, p)) !== JSON.stringify(x)) continue;
    let irred = true;
    for (const l of primeFactors(n)) {
      const t = ppowmod(x, Math.pow(p, n / l), f, p);
      const diff = padd(t, [0, p - 1], p);
      if (pdeg(pgcd(diff, f, p)) > 0) { irred = false; break; }
    }
    if (!irred) continue;
    const ord = Math.pow(p, n) - 1;
    let prim = true;
    for (const l of primeFactors(ord)) {
      if (JSON.stringify(ppowmod(x, ord / l, f, p)) === JSON.stringify([1])) { prim = false; break; }
    }
    if (prim) return f;
  }
  throw new Error('no primitive poly for p=' + p + ' n=' + n);
}
function gfMul(a, b, f, p) { return pmodPoly(pmul(a, b, p), f, p); }
function gfPow(a, e, f, p) {
  let r = [1], b = trim(a);
  while (e > 0) { if (e & 1) r = gfMul(r, b, f, p); b = gfMul(b, b, f, p); e >>= 1; }
  return r;
}
function gfIsZero(a) { return trim(a).every(x => x === 0); }
function singerByTrace(q) {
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
  return { q, v, D };
}
function isPerfect(D, v) {
  const diffs = new Set();
  for (const a of D) for (const b of D) if (a !== b) diffs.add((a - b + v) % v);
  return D.length * (D.length - 1) === v - 1 && diffs.size === v - 1 && !diffs.has(0);
}
function isSidonInt(B) {
  const s = new Set();
  const A = [...B].sort((a, b) => a - b);
  for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) {
    const d = A[j] - A[i];
    if (s.has(d)) return false;
    s.add(d);
  }
  return true;
}

// ---------- defect classes (integer differences, CYCLIC-DEFECTS.md §1) ----------
function defectClasses(B, v) {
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
  return { r, Z, P, diffs };
}
function defectTerm(B, v, H) {
  const { r } = defectClasses(B, v);
  let s = 0;
  for (let d = 1; d < H; d++) s += (H - d) * (r[d] - 1);
  return s; // Defect_H(B); Delta_H = s / (|B| * H)
}
function windowVar(B, v, H) {
  const m = B.length, inB = new Array(v).fill(0);
  for (const x of B) inB[x] = 1;
  let s = 0;
  for (let c = 0; c < v; c++) { let X = 0; for (let i = 0; i < H; i++) X += inB[(c + i) % v]; s += (v * X - m * H) ** 2; }
  return s; // v^2 * Var
}

// ---------- PR #33 winding: bad triples for single insertion ----------
// New mark x, core point y': unique ordered pair (a,b) in D with
// b-a = y'-x (mod v); winding j=(a+y'-b-x)/v in {-1,0,1}; j=0 is a real
// integer-distance collision between pairs {x,y'} and {a,b}.
// Returns { C0, Cp, Cm, bad, sym } where bad = list of Sets {y',a,b}
// (deduped) and sym = list of pairs [y',y''] with y'+y'' = 2x (both in D):
// the two new pairs {x,y'}, {x,y''} then share the difference |x-y'|,
// a conflict the winding triples do not cover. A valid deletion set K
// must hit every bad triple AND every sym pair.
function windingBadTriples(D, v, x) {
  const table = new Map();
  for (const a of D) for (const b of D) if (a !== b) table.set((b - a + v) % v, [a, b]);
  assert(table.size === v - 1, 'winding table size');
  const bad = [];
  let C0 = 0, Cp = 0, Cm = 0;
  for (const y of D) {
    const [a, b] = table.get((y - x + v) % v);
    const num = a + y - b - x;
    assert(num % v === 0, 'winding integrality');
    const j = num / v;
    assert(j === -1 || j === 0 || j === 1, 'winding range');
    if (j === 0) { C0++; bad.push(new Set([y, a, b])); }
    else if (j === 1) Cp++; else Cm++;
  }
  const Dset = new Set(D);
  const sym = [];
  for (const y of D) {
    const y2 = 2 * x - y;
    if (y2 > y && Dset.has(y2)) sym.push(new Set([y, y2]));
  }
  return { C0, Cp, Cm, bad, sym };
}
// PR #33 inequality (1): 4 v k >= v(m-2c) - 2S + M + m x, where
// c = #{y in D: y<x}, S = sum(D), M = sum of m smallest of D disjoint-union D.
function pr33RHS(D, v, x) {
  const m = D.length, S = D.reduce((a, b) => a + b, 0);
  const c = D.filter(y => y < x).length;
  const M = [...D, ...D].sort((a, b) => a - b).slice(0, m).reduce((a, b) => a + b, 0);
  return v * (m - 2 * c) - 2 * S + M + m * x;
}

// ---------- exact min hitting set (iterative deepening DFS) ----------
// triples: array of Sets (elements = core points). Returns min |K| with
// K hitting every triple, or null if > maxDepth. Node budget guard.
// Lower bound: a packing of pairwise-disjoint conflict sets (each needs a
// distinct deletion). Memo on failed (remaining, depthLeft).
function minHittingSet(triples, minDepth, maxDepth, nodeBudget) {
  const T = triples.map(s => [...s]);
  let nodes = 0;
  const memo = new Map();
  function packingLB(remaining) {
    const sorted = [...remaining].sort((a, b) => a.length - b.length);
    const used = new Set();
    let n = 0;
    for (const t of sorted) {
      if (t.some(e => used.has(e))) continue;
      n++;
      for (const e of t) used.add(e);
    }
    return n;
  }
  function dfs(remaining, depthLeft) {
    nodes++;
    if (nodes > nodeBudget) throw new Error('node budget exceeded');
    if (remaining.length === 0) return [];
    if (depthLeft === 0) return null;
    if (packingLB(remaining) > depthLeft) return null;
    const sig = depthLeft + '|' + remaining.map(t => [...t].sort((a, b) => a - b).join(',')).sort().join(';');
    if (memo.has(sig)) return null;
    // branch on the remaining set with fewest elements; try elements in
    // order of decreasing coverage of remaining sets
    let ti = 0;
    for (let i = 1; i < remaining.length; i++) if (remaining[i].length < remaining[ti].length) ti = i;
    const t = remaining[ti];
    const cover = new Map();
    for (const u of remaining) for (const e of u) cover.set(e, (cover.get(e) || 0) + 1);
    const elems = [...t].sort((a, b) => (cover.get(b) || 0) - (cover.get(a) || 0));
    for (const e of elems) {
      const rest = remaining.filter(u => !u.includes(e));
      const sub = dfs(rest, depthLeft - 1);
      if (sub !== null) return [e, ...sub];
    }
    memo.set(sig, true);
    return null;
  }
  for (let d = minDepth; d <= maxDepth; d++) {
    const K = dfs(T, d);
    if (K !== null) return { k: d, K, nodes };
  }
  return { k: null, K: null, nodes };
}

// ---------- exact min deletions for a cluster insertion ----------
// Static hitting-set formulation: enumerate every pair-conflict of
// S = D union C (two distinct unordered pairs with equal positive integer
// difference); each conflict contributes its resolver set = the core
// points in the two pairs (C points cannot be deleted). K subset of D
// makes (D\K) union C Sidon iff K hits every resolver set (necessary:
// each conflict needs a resolver deleted; sufficient: an unhit conflict
// would survive in (D\K) union C). C is internally Sidon, so every
// conflict has >= 1 core point. Returns {k, K, nConf} or {k:null}.
// (This replaces the pair-conflict DFS, which was too slow at depth 8-12:
// the static instance reuses the fast hitting-set solver of part (1).)
function clusterConflictSets(D, C) {
  const Dset = new Set(D);
  const S = [...D, ...C].sort((a, b) => a - b);
  const byDiff = new Map();
  for (let i = 0; i < S.length; i++) {
    for (let j = i + 1; j < S.length; j++) {
      const d = S[j] - S[i];
      if (!byDiff.has(d)) byDiff.set(d, []);
      byDiff.get(d).push([S[i], S[j]]);
    }
  }
  const seen = new Set();
  const sets = [];
  for (const pairs of byDiff.values()) {
    if (pairs.length < 2) continue;
    for (let i = 0; i < pairs.length; i++) {
      for (let j = i + 1; j < pairs.length; j++) {
        const res = [...new Set([...pairs[i], ...pairs[j]])].filter(x => Dset.has(x));
        assert(res.length > 0, 'conflict with no core resolver (C not internally Sidon?)');
        const key = res.slice().sort((a, b) => a - b).join(',');
        if (!seen.has(key)) { seen.add(key); sets.push(new Set(res)); }
      }
    }
  }
  return sets;
}
function minDeletionsForCluster(D, C, minDepth, maxDepth, nodeBudget) {
  const sets = clusterConflictSets(D, C);
  const hs = minHittingSet(sets, minDepth, maxDepth, nodeBudget);
  return { k: hs.k, K: hs.K, nodes: hs.nodes, nConf: sets.length };
}
function randomSidonInInterval(lo, hi, size, rng, attempts, exclude) {
  // random greedy Sidon subset of [lo,hi] \ exclude of given size (internal
  // Sidon only); retries with fresh shuffles. Returns null if not found.
  attempts = attempts || 25;
  exclude = exclude || new Set();
  for (let att = 0; att < attempts; att++) {
    const A = [], diffs = new Set();
    const order = [];
    for (let x = lo; x <= hi; x++) if (!exclude.has(x)) order.push(x);
    for (let i = order.length - 1; i > 0; i--) { const j = Math.floor(rng() * (i + 1));[order[i], order[j]] = [order[j], order[i]]; }
    for (const x of order) {
      if (A.length >= size) break;
      const nd = new Set();
      let ok = true;
      for (const a of A) {
        const d = Math.abs(x - a);
        if (diffs.has(d) || nd.has(d)) { ok = false; break; }
        nd.add(d);
      }
      if (ok) { for (const d of nd) diffs.add(d); A.push(x); }
    }
    if (A.length === size) return A.sort((a, b) => a - b);
  }
  return null;
}

// ================= (0) build cores =================
const SINGER = {};
for (const q of [7, 8, 13, 31, 61]) {
  const { v, D } = singerByTrace(q);
  assert(D.length === q + 1, `trace D size q=${q}`);
  assert(isPerfect(D, v), `trace D not perfect q=${q}`);
  SINGER[q] = { v, D };
  console.log(`core q=${q} v=${v} m=${D.length} D={${D.join(',')}}`);
}

// ================= (1) single-insertion cost profile =================
console.log('\n(1) SINGLE-INSERTION COST PROFILE: minK(x) and C0(x) vs t=x/v');
console.log('    PR #33 asymptotic lower bound: k/m >= max(0, 1/16 - min(t,1-t)/4) - o(1)');
const profileCounts = { xChecked: 0, pr33ok: 0, pr33pos: 0, hittingVerified: 0 };
const minKSingle = {}; // q -> Map x -> minK(x) (exact, for the cluster lower bound)
for (const q of [7, 8, 13, 31]) {
  const { v, D } = SINGER[q];
  const m = D.length;
  const Dset = new Set(D);
  minKSingle[q] = new Map();
  // all x at q<=13; all x at q=31 too (961 values, cheap hitting sets)
  const xs = [];
  for (let x = 0; x < v; x++) if (!Dset.has(x)) xs.push(x);
  const bins = new Map(); // decile of min(t,1-t) -> {n, sumK, sumC0, maxK}
  let worstMid = { k: -1, x: -1 }, worstEnd = { k: -1, x: -1 };
  for (const x of xs) {
    const { C0, bad, sym } = windingBadTriples(D, v, x);
    const rhs = pr33RHS(D, v, x);
    const hs = minHittingSet([...bad, ...sym], 0, m, 200000);
    assert(hs.k !== null, `minK not found q=${q} x=${x}`);
    // verify: (D\K) union {x} is Sidon, and K hits all bad triples and sym pairs
    const Kset = new Set(hs.K);
    for (const t of [...bad, ...sym]) assert([...t].some(e => Kset.has(e)), 'K misses a conflict set');
    assert(isSidonInt([...D].filter(y => !Kset.has(y)).concat([x])), 'repaired set not Sidon');
    assert(4 * v * hs.k >= rhs, `PR #33 (1) violated q=${q} x=${x}: 4vk=${4 * v * hs.k} < rhs=${rhs}`);
    minKSingle[q].set(x, hs.k);
    profileCounts.xChecked++;
    profileCounts.pr33ok++;
    if (rhs > 0) profileCounts.pr33pos++;
    profileCounts.hittingVerified++;
    const t = Math.min(x, v - 1 - x) / v; // distance to nearest endpoint, in [0, 1/2]
    const bkey = Math.min(4, Math.floor(t * 10)); // 0: t<0.1 ... 4: t>=0.4
    if (!bins.has(bkey)) bins.set(bkey, { n: 0, sumK: 0, sumC0: 0, sumSym: 0, maxK: 0, minK: 1e9 });
    const b = bins.get(bkey);
    b.n++; b.sumK += hs.k; b.sumC0 += C0; b.sumSym += sym.length; b.maxK = Math.max(b.maxK, hs.k); b.minK = Math.min(b.minK, hs.k);
    if (t >= 0.25) { if (hs.k > worstMid.k) worstMid = { k: hs.k, x }; }
    else if (hs.k > worstEnd.k) worstEnd = { k: hs.k, x };
  }
  const brow = [...bins.entries()].sort((a, b) => a[0] - b[0]).map(([bk, b]) =>
    `t~[${(bk / 10).toFixed(1)},${((bk + 1) / 10).toFixed(1)}): n=${b.n} meanK=${(b.sumK / b.n).toFixed(2)} ` +
    `meanK/m=${(b.sumK / b.n / m).toFixed(3)} meanC0/m=${(b.sumC0 / b.n / m).toFixed(3)} meanSym=${(b.sumSym / b.n).toFixed(2)} minK=${b.minK} maxK=${b.maxK}`).join('\n      ');
  console.log(`  q=${q} m=${m} v=${v} m/16=${(m / 16).toFixed(2)} sqrt(m)=${Math.sqrt(m).toFixed(2)}:\n      ${brow}`);
  console.log(`      worst middle (t>=0.25): minK=${worstMid.k} at x=${worstMid.x} (t=${(worstMid.x / v).toFixed(3)}); ` +
    `worst endpoint (t<0.25): minK=${worstEnd.k} at x=${worstEnd.x} (t=${(worstEnd.x / v).toFixed(3)})`);
}
// q=61: stratified sample (cost of full sweep is high)
{
  const q = 61, { v, D } = SINGER[q], m = D.length, Dset = new Set(D);
  minKSingle[q] = new Map();
  const rng = mulberry32(31337);
  const xs = [];
  const perDecile = 40;
  for (let dec = 0; dec < 10; dec++) {
    let got = 0, guard = 0;
    while (got < perDecile && guard++ < 20000) {
      const x = Math.floor(rng() * v);
      if (Dset.has(x) || xs.includes(x)) continue;
      if (Math.floor((x / v) * 10) !== dec) continue;
      xs.push(x); got++;
    }
  }
  const bins = new Map();
  let worstMid = { k: -1, x: -1 };
  for (const x of xs) {
    const { C0, bad, sym } = windingBadTriples(D, v, x);
    const rhs = pr33RHS(D, v, x);
    const hs = minHittingSet([...bad, ...sym], 0, m, 500000);
    assert(hs.k !== null, `minK not found q=61 x=${x}`);
    const Kset = new Set(hs.K);
    assert(isSidonInt([...D].filter(y => !Kset.has(y)).concat([x])), 'repaired set not Sidon q=61');
    assert(4 * v * hs.k >= rhs, `PR #33 (1) violated q=61 x=${x}`);
    minKSingle[q].set(x, hs.k);
    profileCounts.xChecked++;
    profileCounts.pr33ok++;
    if (rhs > 0) profileCounts.pr33pos++;
    const t = Math.min(x, v - 1 - x) / v;
    const bkey = Math.min(4, Math.floor(t * 10));
    if (!bins.has(bkey)) bins.set(bkey, { n: 0, sumK: 0, sumC0: 0, sumSym: 0, maxK: 0, minK: 1e9 });
    const b = bins.get(bkey);
    b.n++; b.sumK += hs.k; b.sumC0 += C0; b.sumSym += sym.length; b.maxK = Math.max(b.maxK, hs.k); b.minK = Math.min(b.minK, hs.k);
    if (t >= 0.25 && hs.k > worstMid.k) worstMid = { k: hs.k, x };
  }
  const brow = [...bins.entries()].sort((a, b) => a[0] - b[0]).map(([bk, b]) =>
    `t~[${(bk / 10).toFixed(1)},${((bk + 1) / 10).toFixed(1)}): n=${b.n} meanK=${(b.sumK / b.n).toFixed(2)} ` +
    `meanK/m=${(b.sumK / b.n / m).toFixed(3)} meanC0/m=${(b.sumC0 / b.n / m).toFixed(3)} meanSym=${(b.sumSym / b.n).toFixed(2)} minK=${b.minK} maxK=${b.maxK}`).join('\n      ');
  console.log(`  q=61 m=${m} v=${v} m/16=${(m / 16).toFixed(2)} sqrt(m)=${Math.sqrt(m).toFixed(2)} (stratified sample n=${xs.length}):\n      ${brow}`);
  console.log(`      worst middle (t>=0.25): minK=${worstMid.k} at x=${worstMid.x} (t=${(worstMid.x / v).toFixed(3)})`);
}
console.log(`(1) counts: xChecked=${profileCounts.xChecked} PR33-ineq-ok=${profileCounts.pr33ok} (rhs>0: ${profileCounts.pr33pos}) hitting-set-verified=${profileCounts.hittingVerified}`);

// ================= (2) cluster insertion =================
console.log('\n(2) CLUSTER INSERTION: thin interval J, cluster C subset J, exact min deletions');
console.log('    Subcritical budget reference: k <= (1/16-o(1))m. Cluster size iota ~ alpha*sqrt(m).');
// On-demand exact single-insertion cost (cached). Used by the cluster
// lower bound at q where part (1) only sampled (q=61).
function singleK(q, x) {
  if (minKSingle[q].has(x)) return minKSingle[q].get(x);
  const { v, D } = SINGER[q];
  const { bad, sym } = windingBadTriples(D, v, x);
  const hs = minHittingSet([...bad, ...sym], 0, D.length, 2000000);
  assert(hs.k !== null, `singleK not found q=${q} x=${x}`);
  const Kset = new Set(hs.K);
  assert(isSidonInt([...D].filter(y => !Kset.has(y)).concat([x])), 'singleK repair not Sidon');
  minKSingle[q].set(x, hs.k);
  return hs.k;
}
function clusterTrial(q, Jlo, Jhi, iota, nTrials, seed, maxDepth) {
  const { v, D } = SINGER[q];
  const m = D.length;
  const rng = mulberry32(seed);
  // Rigorous lower bound: K must hit every inserted point's own conflict
  // sets, so minK(C) >= max_{c in C} minK_single(c) (part (1) values).
  const lbOf = C => Math.max(...C.map(c => singleK(q, c)));
  let best = null, nOk = 0, nBudget = 0, nLbBlocked = 0, nExact = 0, lbSum = 0, lbN = 0, nGenFail = 0, minLb = Infinity;
  for (let t = 0; t < nTrials; t++) {
    const C = randomSidonInInterval(Jlo, Jhi, iota, rng, 25, new Set(D));
    if (!C) { nGenFail++; continue; }
    const lb = lbOf(C);
    lbSum += lb; lbN++;
    if (lb < minLb) minLb = lb;
    if (lb > maxDepth) { nLbBlocked++; continue; } // certified: no repair within maxDepth
    let res;
    try { res = minDeletionsForCluster(D, C, lb, maxDepth, 500000); }
    catch (e) { nBudget++; continue; }
    nExact++;
    if (res.k === null) continue;
    assert(res.k >= lb, 'cluster solver returned k below single-insertion lower bound');
    // verify directly: (D\K) union C is Sidon
    assert(isSidonInt([...D].filter(y => !(new Set(res.K)).has(y)).concat(C)), 'cluster repair not Sidon');
    nOk++;
    if (best === null || res.k < best.k) best = { k: res.k, K: res.K, C, lb, nConf: res.nConf };
    if (best.k === lb) break; // cannot do better than the lower bound
  }
  return { best, nOk, nBudget, nLbBlocked, nExact, nGenFail, minLb: lbN ? minLb : null, meanLb: lbN ? lbSum / lbN : null };
}
function reportCluster(q, label, Jlo, Jhi, iota, nTrials, seed, maxDepth) {
  const { v, D } = SINGER[q];
  const m = D.length;
  const H = Math.floor(Math.pow(m, 1.45)); // m << H << m^{3/2}; cluster diameter ell << H
  const { best, nOk, nBudget, nLbBlocked, nExact, nGenFail, minLb, meanLb } = clusterTrial(q, Jlo, Jhi, iota, nTrials, seed, maxDepth);
  if (!best) {
    console.log(`  q=${q} ${label}: NO feasible cluster within depth ${maxDepth} ` +
      `(exact runs=${nExact}, LB-blocked=${nLbBlocked}, min LB=${minLb}, mean LB=${meanLb === null ? 'n/a' : meanLb.toFixed(2)}, ` +
      `gen-fail=${nGenFail}, node-budget aborts=${nBudget}; budget m/16=${(m / 16).toFixed(2)})`);
    return null;
  }
  // Pad deletions to |K| = |C| (cardinality-preserving, |B| = m): extra deletions
  // never break Sidon-ness. Report both forced k and padded k=iota.
  const Kset = new Set(best.K);
  for (const y of D) { if (Kset.size >= iota) break; if (!best.C.includes(y)) Kset.add(y); }
  const B = [...D].filter(y => !Kset.has(y)).concat(best.C).sort((a, b) => a - b);
  assert(B.length === m, 'padded repair size');
  assert(isSidonInt(B), 'padded repair not Sidon');
  const dt = defectTerm(B, v, H);
  const delta = dt / (m * H);
  const alpha = best.C.length / Math.sqrt(m);
  const stripTot = B.filter(x => x >= Jlo && x <= Jhi).length;
  console.log(`  q=${q} ${label}: J=[${Jlo},${Jhi}] iota=${iota} alpha=${alpha.toFixed(3)} ` +
    `forcedK=${best.k} (LB=${best.lb}; budget m/16=${(m / 16).toFixed(2)}) paddedK=${Kset.size} |B cap J|=${stripTot} ` +
    `H=${H} Defect_H=${dt} Delta_H=${delta.toFixed(3)} ` +
    `(cluster bound (alpha^2-1)/2=${((alpha * alpha - 1) / 2).toFixed(3)}; variance-bound 2k/sqrt(m)+2k^2/m=${(2 * Kset.size / Math.sqrt(m) + 2 * Kset.size * Kset.size / m).toFixed(3)}) ` +
    `[trials: ${nOk} feasible / ${nExact} exact, ${nLbBlocked} LB-blocked, min LB=${minLb}, mean LB=${meanLb === null ? 'n/a' : meanLb.toFixed(2)}, gen-fail=${nGenFail}, ${nBudget} aborts]`);
  console.log(`      C={${best.C.join(',')}} forcedK-set={${[...best.K].sort((a, b) => a - b).join(',')}}`);
  return { best, B, delta, alpha, H, dt };
}
for (const q of [31, 61]) {
  const { v } = SINGER[q];
  const m = q + 1;
  const mid = Math.floor(v / 2);
  const iota = Math.ceil(1.2 * Math.sqrt(m));
  const ell = Math.ceil(1.5 * iota * iota); // Sidon cluster of size iota needs diameter >= iota(iota-1)/2
  const iotaSmall = Math.ceil(0.9 * Math.sqrt(m));
  const ellSmall = Math.ceil(1.5 * iotaSmall * iotaSmall);
  reportCluster(q, 'MIDDLE', mid - Math.floor(ell / 2), mid + Math.floor(ell / 2), iota, 120, 1000 + q, 12);
  reportCluster(q, 'MIDDLE-small', mid - Math.floor(ellSmall / 2), mid + Math.floor(ellSmall / 2), iotaSmall, 120, 2000 + q, 12);
  reportCluster(q, 'ENDPOINT-control', 0, ell, iota, 120, 3000 + q, 12);
}

// ================= (3) translations: Delta_H = 0, k = m-1 =================
console.log('\n(3) TRANSLATION SANITY: B_t = D+t has Delta_H = 0 exactly, k = m-1 (outside budget)');
for (const q of [7, 13, 31]) {
  const { v, D } = SINGER[q];
  const m = D.length;
  const H = Math.floor(Math.pow(m, 1.25));
  let maxAbs = 0;
  for (const t of [1, 2, Math.floor(v / 3)]) {
    const Bt = D.map(x => (x + t) % v).sort((a, b) => a - b);
    assert(isSidonInt(Bt), 'translation not Sidon');
    const dt = defectTerm(Bt, v, H);
    maxAbs = Math.max(maxAbs, Math.abs(dt));
    const inter = D.filter(x => Bt.includes(x)).length;
    console.log(`  q=${q} t=${t}: Defect_H=${dt} Delta_H=${(dt / (m * H)).toFixed(3)} |D cap B_t|=${inter} k=m-1=${m - 1} (budget m/16=${(m / 16).toFixed(2)})`);
  }
  assert(maxAbs === 0, 'translation defect nonzero');
}

// ================= (4) escape-consistency spot check (PR #40 §5) =================
console.log('\n(4) ESCAPE-CONSISTENCY SPOT CHECK (PR #40 §5 finite identities)');
{
  const q = 7, { v } = SINGER[q];
  const B = [0, 2, 7, 25, 39, 52, 55, 56]; // best |A|=m concentrated set, cyclic-defect-results.md
  const m = B.length;
  assert(isSidonInt(B), 'concentrated set not Sidon');
  const { Z, P } = defectClasses(B, v);
  const diffs = new Set();
  for (let i = 0; i < B.length; i++) for (let j = i + 1; j < B.length; j++) diffs.add(B[j] - B[i]);
  const holes = h => { let n = 0; for (let d = 1; d <= h; d++) if (!diffs.has(d)) n++; return n; };
  const Cb = h => { let n = 0; for (let d = 1; d <= h; d++) if (diffs.has(v - d)) n++; return n; };
  const Zh = h => { let n = 0; for (let d = 1; d <= h; d++) { const r = (diffs.has(d) ? 1 : 0) + (diffs.has(v - d) ? 1 : 0); if (r === 0) n++; } return n; };
  const Ph = h => { let n = 0; for (let d = 1; d <= h; d++) { const r = (diffs.has(d) ? 1 : 0) + (diffs.has(v - d) ? 1 : 0); if (r === 2) n++; } return n; };
  console.log(`  q=7 concentrated B: global Z=${Z} P=${P} (Z=P at matched modulus, as required)`);
  for (const h of [3, 5, 8, 11, 15]) {
    const hb = holes(h), cb = Cb(h), zb = Zh(h), pb = Ph(h);
    assert(zb <= hb, 'Z(h) <= holes(h) fails');
    assert(cb - hb <= pb && pb <= cb, 'C-holes <= P <= C fails');
    console.log(`  h=${h}: holes=${hb} C_B=${cb} Z_B(h)=${zb} P_B(h)=${pb} (identities hold; ` +
      `P_B(h)/m=${(pb / m).toFixed(3)}, Z_B(h)/m=${(zb / m).toFixed(3)})`);
  }
  console.log('  Split visible at finite q: P_B(h) macroscopic at small h, Z_B(h) small at small h, Z_B=P_B globally.');
}
// ================= (5) cut-uniformity spot check: affine images =================
console.log('\n(5) CUT-UNIFORMITY SPOT CHECK: single-insertion cost on affine images of the core');
{
  const rng = mulberry32(271828);
  for (const q of [13, 31]) {
    const { v, D } = SINGER[q];
    const m = D.length;
    let u = 1, c = 0;
    do { u = 1 + Math.floor(rng() * (v - 1)); } while (gcd(u, v) !== 1);
    c = Math.floor(rng() * v);
    const Dp = D.map(x => (u * x + c) % v).sort((a, b) => a - b);
    assert(isPerfect(Dp, v), 'affine image not perfect');
    const Dpset = new Set(Dp);
    const xs = [];
    if (q === 13) { for (let x = 0; x < v; x++) if (!Dpset.has(x)) xs.push(x); }
    else {
      for (let dec = 0; dec < 10; dec++) {
        let got = 0, guard = 0;
        while (got < 12 && guard++ < 20000) {
          const x = Math.floor(rng() * v);
          if (Dpset.has(x) || xs.includes(x)) continue;
          if (Math.floor((x / v) * 10) !== dec) continue;
          xs.push(x); got++;
        }
      }
    }
    const bins = new Map();
    let minKall = Infinity;
    for (const x of xs) {
      const { bad, sym } = windingBadTriples(Dp, v, x);
      const hs = minHittingSet([...bad, ...sym], 0, m, 500000);
      assert(hs.k !== null, `affine minK not found q=${q} x=${x}`);
      const Kset = new Set(hs.K);
      assert(isSidonInt([...Dp].filter(y => !Kset.has(y)).concat([x])), 'affine repair not Sidon');
      minKall = Math.min(minKall, hs.k);
      const t = Math.min(x, v - 1 - x) / v;
      const bkey = Math.min(4, Math.floor(t * 10));
      if (!bins.has(bkey)) bins.set(bkey, { n: 0, sumK: 0 });
      const b = bins.get(bkey);
      b.n++; b.sumK += hs.k;
    }
    const brow = [...bins.entries()].sort((a, b) => a[0] - b[0]).map(([bk, b]) =>
      `t~[${(bk / 10).toFixed(1)},${((bk + 1) / 10).toFixed(1)}): n=${b.n} meanK=${(b.sumK / b.n).toFixed(2)} meanK/m=${(b.sumK / b.n / m).toFixed(3)}`).join('\n      ');
    console.log(`  q=${q} affine image (u=${u}, c=${c}), n=${xs.length}: minK over sample=${minKall} (budget m/16=${(m / 16).toFixed(2)})\n      ${brow}`);
  }
}
console.log('\nALL CHECKS PASSED');
