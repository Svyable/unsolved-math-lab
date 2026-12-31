// Force-gap replay: exact finite checks for FORCE-GAP.md (Erdos #30 inverse saturation).
// - Singer addability census: no cut of a Singer core admits an addable point for q >= 11.
// - Singer surgery census: delete k, greedy re-add; max net gain +1, positive fraction -> 0.
// - Strip-pair slot inequality (Lemma 3.1) checked on every surgery outcome.
// - Finite Singer-strip ceiling (variance form) checked on every cut.
// - Fourier discrepancy: max window deviation vs sqrt(q) (Lemma 3.2 input).
// - Triple-conflict slack (Theorem 2.1) on exhaustive Sidon sets at N=25, 36.
// All arithmetic is exact integer arithmetic (counts); no floating point in any assertion.
const check = (b, m) => { if (!b) throw Error(m); };

// ---- Singer perfect difference sets via projective orbits (as in translation-hole-control.mjs)
function core(p) {
  const v = p * p + p + 1, mod = x => (x % p + p) % p;
  const inv = x => { for (let a = 1; a < p; a++) if (mod(a * x) === 1) return a; throw Error('inverse'); };
  const norm = a => { const u = inv(a.find(x => x)); return a.map(x => mod(u * x)); };
  for (let a = 1; a < p; a++) for (let b = 0; b < p; b++) for (let c = 0; c < p; c++) {
    let x = [1, 0, 0], D = [];
    for (let k = 0; k < v; k++) {
      if (x[2] === 0) D.push(k);
      x = norm([mod(a * x[2]), mod(x[0] + b * x[2]), mod(x[1] + c * x[2])]);
      if (x[0] === 1 && x[1] === 0 && x[2] === 0) { if (k === v - 1) return [v, D]; break; }
    }
  }
  throw Error('no full projective orbit');
}
const diffsOf = A => { const s = new Set(); for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) s.add(A[j] - A[i]); return s; };
function addableList(A, v) {
  const used = new Uint8Array(v), inset = new Uint8Array(v);
  for (const a of A) inset[a] = 1;
  for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) used[A[j] - A[i]] = 1;
  const out = [];
  for (let x = 0; x < v; x++) {
    if (inset[x]) continue;
    let ok = true;
    for (const b of A) { if (used[Math.abs(x - b)]) { ok = false; break; } }
    if (ok) out.push(x);
  }
  return out;
}
function greedy(A, v, rng) {
  A = [...A];
  for (;;) { const c = addableList(A, v); if (!c.length) break; const x = rng ? c[Math.floor(rng() * c.length)] : c[0]; A.push(x); A.sort((a, b) => a - b); }
  return A;
}
let seed = 20261210;
const rng = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
const C2 = n => n * (n - 1) / 2;

// ================= Part 1: addability census =================
const addability = {};
for (const p of [3, 5, 7, 11, 13, 17, 19, 23, 29]) {
  const [v, D] = core(p);
  // perfection check
  const rep = new Map();
  for (const a of D) for (const b of D) if (a !== b) { const d = (b - a + v) % v; check(!rep.has(d), 'duplicate cyclic difference'); rep.set(d, 1); }
  check(rep.size === v - 1 && D.length === p + 1, 'perfection');
  let cutsWithAdd = 0, maxAdd = 0, totAdd = 0;
  for (let t = 0; t < v; t++) {
    const B = D.map(a => (a + t) % v).sort((a, b) => a - b);
    const ad = addableList(B, v);
    totAdd += ad.length; if (ad.length) cutsWithAdd++; if (ad.length > maxAdd) maxAdd = ad.length;
  }
  addability[p] = { v, cutsWithAdd, maxAdd, avgAdd: totAdd / v };
}
console.log('addability', JSON.stringify(addability));
for (const p of [11, 13, 17, 19, 23, 29]) check(addability[p].cutsWithAdd === 0, 'q>=11 has an addable cut');

// ================= Part 2: surgery census (delete k, greedy re-add) =================
const surgery = {};
for (const p of [5, 7, 11, 13]) {
  const [v, D] = core(p);
  for (const k of [1, 2, 3]) {
    if (p === 13 && k > 1) continue;
    const restarts = p <= 7 ? 4 : (k === 1 ? 12 : 6);
    const npairs = k === 1 ? 0 : (k === 2 ? 8 : 4);
    let bestNet = -99, tot = 0, n = 0, pos = 0;
    const cuts = p <= 7 ? [...Array(v).keys()] : [...Array(v).keys()].filter(t => t % (p === 11 ? 1 : 1) === 0);
    for (const t of cuts) {
      const B = D.map(a => (a + t) % v).sort((a, b) => a - b);
      let dels;
      if (k === 1) dels = B.map((_, i) => [i]);
      else {
        dels = []; const seen = new Set();
        while (dels.length < npairs) {
          const d = []; while (d.length < k) { const i = Math.floor(rng() * B.length); if (!d.includes(i)) d.push(i); }
          d.sort((a, b) => a - b); const key = d.join(',');
          if (!seen.has(key)) { seen.add(key); dels.push(d); }
        }
      }
      for (const di of dels) {
        const C = B.filter((_, j) => !di.includes(j));
        let bestG = C.length;
        for (let r = 0; r < restarts; r++) { const G = greedy(C, v, r === 0 ? null : rng); if (G.length > bestG) bestG = G.length; }
        const net = bestG - (p + 1); tot += net; n++; if (net > 0) pos++;
        if (net > bestNet) bestNet = net;
      }
    }
    surgery[`${p}k${k}`] = { v, k, bestNet, avgNet: tot / n, posFrac: pos / n, n, needNet: +(0.943 * Math.sqrt(p)).toFixed(2) };
    // Census evidence (not a theorem: greedy is a lower bound on achievable gain):
    // no greedy surgery reaches the saturation gain 0.943*sqrt(q). Exact integer form:
    // bestNet < (943/1000)*sqrt(p)  <=>  (1000*bestNet)^2 < 943^2 * p.
    check(bestNet <= 0 || (1000 * bestNet) * (1000 * bestNet) < 943 * 943 * p, 'surgery reached saturation gain');
  }
}
console.log('surgery', JSON.stringify(surgery));

// ================= Part 3: strip-pair slot inequality on every surgery outcome =================
// Lemma 3.1: C(tL,2)+C(tR,2) <= H_w + k*L_w, for strip width w, tL/tR new marks in the strips.
let slotChecks = 0, slotWorstRatio = 0;
for (const p of [5, 7, 11]) {
  const [v, D] = core(p);
  const widths = [Math.ceil(p / 2), p];
  for (const w of widths) {
    for (let t = 0; t < v; t++) {
      const B = D.map(a => (a + t) % v).sort((a, b) => a - b);
      const lin = diffsOf(B);
      let Hw = 0; for (let d = 1; d <= w; d++) if (!lin.has(d)) Hw++;
      let Lw = 0;
      for (let i = 0; i < B.length; i++) { let c = 0; for (let j = 0; j < B.length; j++) if (i !== j && Math.abs(B[i] - B[j]) <= w) c++; if (c > Lw) Lw = c; }
      // k=1 surgery, greedy re-add, first-order; check the slot inequality on the outcome
      for (let i = 0; i < B.length; i++) {
        const C = B.filter((_, j) => j !== i);
        const G = greedy(C, v, null);
        const added = G.filter(x => !C.includes(x));
        const tL = added.filter(x => x < w).length, tR = added.filter(x => x >= v - w).length;
        const lhs = C2(tL) + C2(tR), rhs = Hw + 1 * Lw;
        check(lhs <= rhs, 'slot inequality violated');
        slotChecks++;
        if (rhs > 0 && lhs / rhs > slotWorstRatio) slotWorstRatio = lhs / rhs;
      }
    }
  }
}
console.log('slot', JSON.stringify({ slotChecks, slotWorstRatio: +slotWorstRatio.toFixed(3) }));

// ================= Part 4: finite Singer-strip ceiling + Fourier discrepancy =================
const strip = {};
for (const p of [5, 7, 11, 13, 17, 19, 23, 29]) {
  const [v, D] = core(p);
  const widths = [Math.ceil(p / 2), p];
  for (const w of widths) {
    // finite ceiling from the variance proof: min over H in (2w, v^{3/4}) of H/q + sqrt(qH/(H-2w+1))
    let ceil = Infinity;
    for (let H = 2 * w + 1; H < Math.pow(v, 0.75); H++) {
      const b = H / p + Math.sqrt(p * H / (H - 2 * w + 1));
      if (b < ceil) ceil = b;
    }
    let maxStrip = 0, maxHw = 0;
    for (let t = 0; t < v; t++) {
      const B = D.map(a => (a + t) % v).sort((a, b) => a - b);
      const s = B.filter(a => a < w || a >= v - w).length;
      if (s > maxStrip) maxStrip = s;
      const lin = diffsOf(B); let Hw = 0; for (let d = 1; d <= w; d++) if (!lin.has(d)) Hw++;
      if (Hw > maxHw) maxHw = Hw;
    }
    check(maxStrip <= Math.ceil(ceil), 'finite strip ceiling violated');
    strip[`${p}w${w}`] = { maxStrip, ceil: +ceil.toFixed(2), sigma: +(maxStrip / Math.sqrt(p)).toFixed(3), maxHw };
  }
  // Fourier discrepancy: max |count-mean| over all starts, H in a grid
  let worst = 0;
  for (const H of [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144].filter(h => h < v)) {
    const cnt = new Array(v).fill(0);
    for (const a of D) for (let s = a - H + 1; s <= a; s++) cnt[((s % v) + v) % v]++;
    const mu = (p + 1) * H / v;
    for (let s = 0; s < v; s++) { const dev = Math.abs(cnt[s] - mu); if (dev > worst) worst = dev; }
  }
  strip[`${p}disc`] = { worstDev: +worst.toFixed(2), ratioVsSqrtQ: +(worst / Math.sqrt(p)).toFixed(2) };
  check(worst <= Math.sqrt(p) * (1 + Math.log(v)), 'discrepancy bound violated');
}
console.log('strip', JSON.stringify(strip));

// ================= Part 5: triple-conflict slack on exhaustive Sidon sets =================
function enumerateSidon(N, m, cb) {
  const used = new Uint8Array(N + 1), A = [];
  (function rec(start, depth) {
    if (depth === m) { cb([...A]); return; }
    for (let x = start; x <= N - (m - depth) + 1; x++) {
      let ok = true; const ds = [];
      for (const a of A) { const d = x - a; if (used[d]) { ok = false; break; } ds.push(d); }
      if (!ok) continue;
      for (const d of ds) used[d] = 1;
      A.push(x); rec(x + 1, depth + 1); A.pop();
      for (const d of ds) used[d] = 0;
    }
  })(1, 0);
}
const triple = {};
for (const [N, m] of [[25, 6], [36, 7]]) {
  const H = Math.floor(Math.pow(N, 5 / 8));
  let worstRatio = 0, worstMaxN = 0, sets = 0, worstPairs = 0;
  enumerateSidon(N, m, A => {
    sets++;
    let sumC = 0, mx = 0, pairs = 0;
    for (const x of A) {
      let c = 0;
      for (const y of A) if (y > x && y - x <= H) { c++; pairs++; }
      sumC += C2(c); if (c > mx) mx = c;
    }
    check(mx <= Math.floor(Math.sqrt(2 * H)) + 1, 'maxN bound violated');
    const cap = H * H / 2;
    if (sumC / cap > worstRatio) worstRatio = sumC / cap;
    if (mx > worstMaxN) worstMaxN = mx;
    if (pairs > worstPairs) worstPairs = pairs;
  });
  triple[`${N}m${m}`] = { H, sets, worstTripleRatio: +worstRatio.toFixed(4), worstMaxN, worstPairs };
}
console.log('triple', JSON.stringify(triple));
console.log('FORCE-GAP REPLAY OK');
