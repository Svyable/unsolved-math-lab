// Exact finite checks for the two parity mechanisms; no Følner-limit claim.
import assert from "node:assert/strict";

const modulus = 2 ** 12;
function v(x) {
  if (!x) return 0;
  let e = 12;
  while (x % 2 === 0) { x /= 2; --e; }
  return e;
}
let stable = 0, edges = 0;
for (let x = 0; x < modulus; ++x) {
  const y = (2 * x) % modulus;
  if (x && y) {
    assert.equal(v(x) - v(y), 1);
    ++edges;
  }
  for (let g = 0; g < modulus; g += 32) {
    if (v(x) > v(g)) {
      assert.equal(v((x + g) % modulus), v(x));
      ++stable;
    }
  }
}

function cycleColour(next, weights, cutoff) {
  const colour = weights.map(() => -2);
  let shortLost = 0, longLost = 0, total = 0;
  for (let x = 0; x < weights.length; ++x) {
    if (colour[x] !== -2) continue;
    const cyc = [];
    let y = x;
    do { cyc.push(y); y = next[y]; } while (y !== x);
    const m = cyc.length;
    if (m % 2 && m <= cutoff) {
      for (const z of cyc) { colour[z] = -1; shortLost += weights[z]; }
    } else if (m % 2) {
      const i = cyc.reduce((least, z, j) => weights[z] < weights[cyc[least]] ? j : least, 0);
      colour[cyc[i]] = -1;
      longLost += weights[cyc[i]];
      for (let j = 1; j < m; ++j) colour[cyc[(i + j) % m]] = j % 2;
    } else {
      for (let j = 0; j < m; ++j) colour[cyc[j]] = j % 2;
    }
  }
  for (let x = 0; x < weights.length; ++x) {
    assert.ok(colour[x] >= -1);
    if (colour[x] >= 0) assert.notEqual(colour[x], colour[next[x]]);
    total += weights[x];
  }
  assert.ok(longLost * (cutoff + 1) <= total);
  return {colour, shortLost, longLost, total};
}

const N = 127; // 2 has order seven on the nonzero residue classes.
const sample = cycleColour(Array.from({length: N}, (_, x) => 2*x % N),
  Array.from({length: N}, (_, x) => (6000 + 53*x*x + 7*x) % 1489), 5);
assert.ok(sample.shortLost > 0 && sample.longLost > 0);

const n = 5, n7 = 7 ** n;
function mul2F7(x) {
  let y = 0;
  for (let power = 1; x; power *= 7, x = Math.floor(x/7))
    y += (2 * (x % 7) % 7) * power;
  return y;
}
const sq = Array.from({length: n7}, (_, x) => mul2F7(x));
for (let x = 1; x < n7; ++x) {
  assert.notEqual(sq[x], x);
  assert.equal(sq[sq[sq[x]]], x);
}
const f7 = cycleColour(sq, sq.map(() => 1), 1);
assert.equal(f7.colour.filter(c => c === 0).length, (n7-1)/3);
assert.equal(f7.colour.filter(c => c === 1).length, (n7-1)/3);
console.log(JSON.stringify({pruferEdges: edges, pruferStableTranslations: stable,
  weightedOddCycles: {shortLost: sample.shortLost, longLost: sample.longLost, total: sample.total},
  F7dimension: n, F7points: n7, F7maxDoublingIndependent: (n7-1)/3}));
