// Recompute the table in lens-one-carry-v38.md using integral binomial coefficients.
// This tests only the arithmetic of the proposed BP calculation.
import assert from "node:assert/strict";

function choose(n, k) {
  assert.ok(k >= 0 && k <= n);
  let c = 1n;
  for (let j = 1; j <= Math.min(k, n - k); ++j) {
    c = c * BigInt(n - j + 1) / BigInt(j);
  }
  return c;
}

function* split(total, length) {
  if (length === 1) {
    yield [total];
    return;
  }
  for (let t = 0; t <= total; ++t) {
    for (const tail of split(total - t, length - 1)) yield [t, ...tail];
  }
}

for (const [p, r, u, count, residue] of [
  [2, 2, 3, 4, 2], [2, 4, 6, 20, 2], [3, 3, 4, 45, 6],
  [3, 4, 5, 165, 6], [5, 3, 4, 325, 15]
]) {
  const Q = p ** u;
  const w = Array.from({ length: r }, (_, i) => (p - 1) * p ** i);
  const b = w.slice(2).map(x => x + p * p);
  const B = b.reduce((x, y) => x + y, 0);
  assert.ok(B + p * p <= Q - Q / p);
  const e = [Q / p + B, Q - Q / p, ...b.map(x => Q - x)];
  assert.ok(e.every((x, i) => 0 < x && x + w[i] < Q));
  let seen = 0;
  const survivors = [];
  for (const z of split(p * p - 1, r)) {
    ++seen;
    const a = e.map((x, i) => x - z[i] + (i < 2 ? w[i] : 0));
    assert.equal(a.reduce((x, y) => x + y), (r - 1) * Q);
    let c = choose(Q + B, a[1]);
    for (let i = 2; i < r; ++i) c *= choose(e[i], a[i]);
    const mod = Number(c % BigInt(p * p));
    if (mod !== 0) survivors.push([a, mod]);
  }
  assert.equal(seen, count);
  assert.deepEqual(survivors, [[e, residue]]);
  console.log({ p, r, u, tuples: seen, residue });
}
