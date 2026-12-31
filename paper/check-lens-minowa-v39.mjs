// Run with node paper/check-lens-minowa-v39.mjs from the worktree root.
// Arithmetic checks for lens-minowa-v39.md, Sections 2 and 3.
// This neither verifies BP nonvanishing nor computes sectional category.
import assert from 'node:assert/strict';

const sum = xs => xs.reduce((a, b) => a + b, 0);

function nextPower(p, bound) {
  let M = 1;
  while (M <= bound) M *= p;
  return M;
}

// v_p binom(u+v,v) by Legendre and independently by Kummer.
// In the sampling range all exponents and intermediate powers are < 2^53.
function valuation(p, u, v) {
  assert(u >= 0 && v >= 0);
  let legendre = 0;
  for (let d = p; d <= u + v; d *= p)
    legendre += Math.floor((u + v) / d) - Math.floor(u / d) - Math.floor(v / d);
  let carries = 0, incoming = 0;
  while (u + v + incoming > 0) {
    incoming = Number(u % p + v % p + incoming >= p);
    carries += incoming;
    u = Math.floor(u / p);
    v = Math.floor(v / p);
  }
  assert.equal(carries, legendre);
  return legendre;
}

// The middle leaves are i=2,...,r-1. All arrays here use paper order.
function exponents(p, r, B, M, A, b) {
  const w = Array.from({length: r}, (_, i) => (p - 1) * p ** i);
  const s = valuation(p, A, b);
  assert(A >= 1 && b >= 1 && A % M === 0 && b % M + s * w[1] < M);
  const leaves = w.slice(2).map(x => B - s * x);
  const m = [b + s * w[1], ...leaves.map(() => B), A + s * w[0]];
  assert(m.every(x => x <= B) && leaves.every(x => x >= 0));
  const J = A + b + sum(leaves);
  assert.equal(J, A + b + (r - 2) * B - s * (p ** r - p ** 2));
  assert.equal(sum(m) - J, s * (p ** r - 1));
  return {s, w, leaves, m, J};
}

// One 32-bit stream across all (p,r), in the order below, starting at 12345.
// For each pair take n=1,...,120, then 80 draws in [1,2^32].
let seed = 12345;
function sample() {
  seed = (Math.imul(1103515245, seed) + 12345) >>> 0;
  return seed + 1;
}

let fallback = 0, negative = 0, central = 0, positive = 0, backedOff = 0;
const byS = [0, 0, 0]; // s=0, s=1, s>=2
for (const p of [2, 3, 5, 7, 11, 13]) for (let r = 2; r <= 6; r++) {
  const w1 = p - 1, w2 = p * w1, C = p ** r - 1 + (p + 1) * w2;
  for (let i = 0; i < 200; i++) {
    const n = i < 120 ? i + 1 : sample();
    const B = Math.floor((n - 1) / 2);
    let L = 0;
    while (p ** (L + 1) <= n) L++;
    if (B <= C * L) {
      assert(n <= 2 * C * L + 2);
      fallback++;
      continue;
    }
    const M = nextPower(p, w2 * L);
    const A = M * Math.floor((B - w1 * L) / M), b0 = B - w2 * L;
    const b = Math.min(b0, M * (Math.floor(b0 / M) + 1) - 1 - w2 * L);
    assert(L === 0 ? M === 1 && A === B && b === B : M <= p * w2 * L);
    assert(A <= B - w1 * L && A + M > B - w1 * L);
    assert(B - b <= 2 * w2 * L && b % M + w2 * L < M);
    // Independently find the largest allowed b by descending from b0.
    let candidate = b0;
    while (candidate % M + w2 * L >= M) candidate--;
    assert.equal(b, candidate);
    if (b < b0) backedOff++;
    const {s, m, J} = exponents(p, r, B, M, A, b);
    assert(s <= L && m.every(x => 2 * x + 1 <= n));
    assert(r * B - J <= (p ** r - 1 + w2) * L + M - 1);
    assert(r * B - J <= C * L && r * n - 2 * J <= 2 * r + 2 * C * L);
    byS[Math.min(s, 2)]++;
    // All q. Extra leaf shifts H only decrease e_r and cannot lower valuation.
    for (let q = -s * w1; q <= s * w2; q++) {
      const v = valuation(p, A - q, b + q);
      const e1 = s * w2 - q, erMax = s * w1 + q;
      if (q > 0) {
        assert(v >= s + 1 && e1 + erMax < v * (p ** 2 - 1));
        positive++;
      } else if (q < 0) {
        assert(v >= s && erMax < v * w1);
        negative++;
      } else {
        assert(v === s && erMax === v * w1);
        central++;
      }
    }
  }
}
assert.deepEqual([fallback, central, negative + central + positive], [3470, 2530, 441776]);
assert.deepEqual(byS, [166, 205, 2159]);
console.log('Section 3 samples', {fallback, backedOff, byS, negative, central, positive});

// Independent small tests of Section 2. Compute absolute coefficients exactly.
// Choose A=M and b/M with s trailing digits p-1 when s>0, testing both
// endpoints of the allowed residue interval. Enumerate every h_i with e_i>=0.
function choose(n, k) {
  assert(0 <= k && k <= n);
  let c = 1n;
  for (let i = 1; i <= k; i++) c = c * BigInt(n - i + 1) / BigInt(i);
  return c;
}

let examples = 0, terms = 0;
for (const p of [2, 3, 5]) for (const r of [2, 3, 4]) for (const s of [0, 1, 2]) {
  const w1 = p - 1, w2 = p * w1, M = nextPower(p, s * w2), A = M;
  for (const residue of new Set([0, M - 1 - s * w2])) {
    const b = M * (s ? p ** s - 1 : p) + residue;
    const B = 1 + Math.max(A + s * w1, b + s * w2, s * w1 * p ** (r - 1));
    const data = exponents(p, r, B, M, A, b);
    assert.equal(data.s, s);
    const {w, leaves, m, J} = data;
    let candidates = 0;
    for (let q = -s * w1; q <= s * w2; q++) {
      function visit(h, H, c) {
        if (h.length < leaves.length) {
          const j = leaves[h.length];
          for (let t = 0; t <= Math.min(j, s * w1 + q - H); t++)
            visit([...h, t], H + t, c * choose(j, t));
          return;
        }
        const a = [b + q, ...leaves.map((j, i) => j - h[i]), A - q + H];
        assert.equal(sum(a), J);
        const e = m.map((x, i) => x - a[i]);
        assert(e.every(x => x >= 0) && sum(e) === s * (p ** r - 1));
        let v = 0;
        while (c % BigInt(p) === 0n) {
          c /= BigInt(p);
          v++;
        }
        if (q === 0 && H === 0) {
          assert.equal(v, s);
          assert.deepEqual([e[r - 1], ...e.slice(0, -1)], w.map(x => s * x));
          candidates++;
        } else if (q > 0) {
          assert(v >= s + 1 && e[0] + e[r - 1] < v * (p ** 2 - 1));
        } else {
          assert(v >= s && e[r - 1] < v * w1);
        }
        terms++;
      }
      visit([], 0, choose(A + b, A - q));
    }
    assert.equal(candidates, 1);
    examples++;
  }
}
console.log('Section 2 exact coefficient checks', {examples, terms});
console.log('Arithmetic only. BP nonvanishing and topological bounds are not verified.');
