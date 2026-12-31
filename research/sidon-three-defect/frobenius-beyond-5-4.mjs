// Frobenius deficit beyond q^(5/4) — bootstrap replay (Sven item #8).
//
// Verifies, with exact/asymptotic arithmetic (Node stdlib only), the finite
// parameter arithmetic behind FROBENIUS-BEYOND-5-4.md:
//
//   (1) Bullet-1 range extension: the original bullet-1 proof of
//       FROBENIUS-CLUSTER-DEFICIT.md (commit e4b47f8), with s = q*w1
//       substituted, gives M_q(s) = o(sqrt(q)) for s <= q*w1(q),
//       w1 = (log q)(log log q)^2, with the ORIGINAL parameters
//       t0 in [(log q)^4, p(log q)^4], J0 = floor(log q / (16 log log q)),
//       H0 = floor(q^(11/8)). Checks the five constraints (loss, window,
//       correction, strip, s/q << t0) along a ladder q = p^e.
//   (2) Bootstrap interval: at s = q^(5/4)*S, S = (log q)^(1/4), the
//       multiplier window [q^(1/4)*S/w1, q^(1/4)/(S*om)] (om = (log q)^(1/4))
//       contains a power of p. Exhibits t and verifies both derived
//       conditions (overlap scale s/t <= q*w1; window t*s <= q^(3/2)/om)
//       with explicit margins. Contrast: the SIDON-overlap interval
//       (s/q, q^(3/2)/s) is EMPTY at s = q^(5/4) (exponents equal).
//   (3) Iteration constants: alpha_{k+1} = 3/4 + alpha_k/2,
//       c_{k+1} = (c_k + sqrt(2 - c_k^2))/2 from (5/4, 1/sqrt(2)).
//       Verifies the budget quadratic at each step.
//   (4) Terminal wall: averaging lower bound (q+1)*q^(3/2)/(v*sqrt(q))
//       at s = q^(3/2) is an exact rational -> 1 (BigInt).
//
// What this does NOT check: the asymptotic conclusions themselves (the
// o(1) terms need q -> infinity; J0 ~ log q / log log q grows so slowly
// that no computable q exhibits the deficit). The finite content is the
// parameter arithmetic; the asymptotic conclusion is the written proof.
// Logs are natural logs throughout.
'use strict';
const ck = (b, m) => { if (!b) throw new Error('FAIL: ' + m); };
const LN2 = Math.log(2);
const fmt = (x, d = 4) => Number(x).toFixed(d);

// ---------- (1) Bullet-1 range extension: parameter checks ----------
console.log('=== (1) Bullet-1 extension: s <= q*w1, w1 = (log q)(log log q)^2 ===');
console.log('params: t0 = least p-power >= (log q)^4, J0 = floor(log q/(16 log log q)), H0 = q^(11/8)');
const ladder = [8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1500];
const firstPass = {};
for (const p of [2, 3, 5]) {
  const lnp = Math.log(p);
  for (const e of ladder) {
    const L = e * lnp;                 // log q (natural)
    if (L <= 1) continue;
    const lnL = Math.log(L);
    if (lnL <= 0) continue;
    const w1 = L * lnL * lnL;
    const J0 = Math.floor(L / (16 * lnL));
    const k0 = Math.ceil((4 * Math.log(L)) / lnp - 1e-12); // t0 = p^k0 >= L^4
    const t0log = k0 * lnp;            // log t0
    ck(t0log >= 4 * Math.log(L) - 1e-9, 't0 >= (log q)^4');
    ck(t0log < 4 * Math.log(L) + lnp + 1e-9, 't0 < p (log q)^4');
    if (J0 < 2) { console.log(`p=${p} e=${e} q=p^${e}: J0=${J0} < 2 (asymptotic regime not reached)`); continue; }
    // (a) loss: J0^(3/2) sqrt(w1) << (log q)^2
    const lossRatio = Math.pow(J0, 1.5) * Math.sqrt(w1) / (L * L);
    // (b) window: t0^(J0-1) * q * w1 << q^(11/8)  [logs]
    const winLHS = (J0 - 1) * t0log + L + Math.log(w1);
    const winRHS = (11 / 8) * L;
    // (c) correction: J0 * q^(11/8) << q^(3/2)  <=> log J0 < L/8
    const corrMargin = L / 8 - Math.log(J0);
    // (d) strip: (t0^(J0-1)+1) * q * w1 < v ~= q^2  [logs, factor 2 slack]
    const stripLHS = (J0 - 1) * t0log + L + Math.log(w1) + Math.log(2);
    // (e) s/q << t0: w1 < (log q)^4
    const sMargin = 4 * Math.log(L) - Math.log(w1);
    const ok = lossRatio < 1 && winLHS < winRHS && corrMargin > 0 && stripLHS < 2 * L && sMargin > 0;
    console.log(`p=${p} e=${e}: J0=${J0} t0=p^${k0} lossRatio=${fmt(lossRatio)} winMargin/L=${fmt((winRHS - winLHS) / L)} corrMargin=${fmt(corrMargin)} stripMargin/L=${fmt((2 * L - stripLHS) / L)} sMargin=${fmt(sMargin)} ${ok ? 'PASS' : 'FAIL'}`);
    ck(ok, `bullet-1 extension checks at p=${p} e=${e}`);
    if (!(p in firstPass)) firstPass[p] = e;
  }
}
console.log('first e with J0>=2 and all five constraints: ' + JSON.stringify(firstPass));

// ---------- (2) Bootstrap interval at s = q^(5/4) * S ----------
// Contrast first: Sidon-overlap interval (s/q, q^(3/2)/s) at s = q^(5/4).
console.log('\n=== (2) Bootstrap interval (contrast: Sidon interval empty at 5/4) ===');
console.log('Sidon version: log(s/q) = L/4, log(q^(3/2)/s) = 3L/2 - 5L/4 = L/4: EQUAL, interval empty at every q.');
console.log('Bootstrap version: lower t >= s/(q w1) = q^(1/4) S/w1, upper t <= q^(3/2)/(s om) = q^(1/4)/(S om).');
const firstBoot = {};
for (const p of [2, 3, 5]) {
  const lnp = Math.log(p);
  for (const e of ladder) {
    const L = e * lnp;
    if (L <= 1) continue;
    const lnL = Math.log(L);
    if (lnL <= 0) continue;
    const w1 = L * lnL * lnL;
    const S = Math.pow(L, 0.25), om = Math.pow(L, 0.25);
    const lo = (L / 4 + Math.log(S) - Math.log(w1)) / lnp;  // log_p(lower)
    const hi = (L / 4 - Math.log(S) - Math.log(om)) / lnp;  // log_p(upper)
    const width = hi - lo;
    // t must be a power p^k with k >= 1: t = 1 is the identity (images coincide).
    const kLo = Math.max(1, Math.ceil(lo + 1e-9)), kHi = Math.floor(hi - 1e-9);
    if (kLo > kHi) { console.log(`p=${p} e=${e}: width=${fmt(width)} log_p units, no p-power (kLo=${kLo} > kHi=${kHi})`); continue; }
    const tlog = kLo * lnp;
    // margins on the defining inequalities (log units; float error ~1e-12)
    const mLo = tlog - (L / 4 + Math.log(S) - Math.log(w1));
    const mHi = (L / 4 - Math.log(S) - Math.log(om)) - tlog;
    // derived: overlap scale s/t <= q w1  <=> (5/4)L + log S - tlog <= L + log w1
    const mOver = (L + Math.log(w1)) - ((5 / 4) * L + Math.log(S) - tlog);
    // derived: window t*s <= q^(3/2)/om  <=> tlog + (5/4)L + log S <= (3/2)L - log om
    const mWin = ((3 / 2) * L - Math.log(om)) - (tlog + (5 / 4) * L + Math.log(S));
    console.log(`p=${p} e=${e}: width=${fmt(width)} t=p^${kLo} margins lo=${fmt(mLo)} hi=${fmt(mHi)} overlap=${fmt(mOver)} window=${fmt(mWin)}`);
    ck(mLo > 1e-6 && mHi > 1e-6 && mOver > 1e-6 && mWin > 1e-6, `bootstrap interval at p=${p} e=${e}`);
    if (!(p in firstBoot)) firstBoot[p] = { e, k: kLo };
  }
}
console.log('first e with a p-power in the bootstrap interval: ' + JSON.stringify(firstBoot));

// ---------- (3) Iteration constants ----------
console.log('\n=== (3) Iteration: alpha_{k+1} = 3/4 + alpha_k/2, c_{k+1} = (c_k + sqrt(2-c_k^2))/2 ===');
let alpha = 5 / 4, c = 1 / Math.SQRT2, d = 1 - 1 / Math.SQRT2; // d_k = 1 - c_k, stable recurrence below
for (let k = 0; k <= 7; k++) {
  // verify alpha_k = 3/2 - 2^(-2-k) exactly (rational)
  const alphaExact = 3 / 2 - Math.pow(2, -2 - k);
  ck(Math.abs(alpha - alphaExact) < 1e-15, `alpha_${k} closed form`);
  ck(d > 0 && alpha < 1.5, `d_${k} > 0, alpha_${k} < 3/2`);
  const cStr = k <= 4 ? c.toFixed(12) : '(1 - d_k, below double resolution)';
  console.log(`k=${k}: alpha=${alpha.toFixed(6)} (3/2-alpha=${(1.5 - alpha).toExponential(3)}) c=${cStr} 1-c=${d.toExponential(3)}`);
  if (k === 7) break;
  const cNext = (c + Math.sqrt(2 - c * c)) / 2;
  if (k <= 3) {
    // budget quadratic: 2 x^2 - 2 c_k x + c_k^2 - 1 = 0 at x = c_{k+1}
    const resid = 2 * cNext * cNext - 2 * c * cNext + c * c - 1;
    ck(Math.abs(resid) < 1e-12, `budget quadratic k=${k} resid=${resid}`);
  }
  // Stable deficit recurrence: d_{k+1} = d_k (f + d_k - 1) / (2 (1 + f)),
  // f = sqrt(1 + 2 d_k - d_k^2), with f - 1 = (2 d_k - d_k^2)/(f + 1)
  // (no cancellation; d_{k+1} ~ d_k^2 / 2, so doubles lose c_k past k=4).
  const f = Math.sqrt(1 + 2 * d - d * d);
  const fMinus1 = (2 * d - d * d) / (f + 1);
  const dNext = d * (fMinus1 + d) / (2 * (1 + f));
  ck(dNext > 0 && dNext < d, `deficit shrinks k=${k}`);
  alpha = 3 / 4 + alpha / 2; c = cNext; d = dNext;
}

// ---------- (4) Terminal wall: averaging lower bound at s = q^(3/2) ----------
console.log('\n=== (4) Terminal wall: M_q(q^(3/2))/sqrt(q) >= (q+1)q/(q^2+q+1) -> 1 ===');
console.log('exact rational (BigInt), q = 2^(2m), s = q^(3/2) = 2^(3m) exact:');
let prev = -1n;
for (let m = 1; m <= 12; m++) {
  const q = 2n ** BigInt(2 * m);
  const v = q * q + q + 1n;
  const num = (q + 1n) * q, den = v;   // LB = (q+1) q / v
  ck(num < den, 'LB < 1');
  ck(prev === -1n || num * prevDen > prev * den, 'LB increasing');
  // decimal expansion to 12 digits
  let s = '', rem = num;
  for (let i = 0; i < 12; i++) { rem *= 10n; s += (rem / den).toString(); rem %= den; }
  console.log(`q=2^${2 * m}: LB = 0.${s} (1-LB ~ ${(Number(den - num) / Number(den)).toExponential(2)})`);
  prev = num; var prevDen = den;
}
console.log('For s = q^alpha, alpha > 3/2: lower bound q^(alpha-3/2) -> infinity, so NO deficit');
console.log('constant < 1 is possible at any s >= q^(3/2). The Frobenius deficit range is exactly alpha < 3/2.');

console.log('\nBOOTSTRAP REPLAY COMPLETE');
