// Run with Node.js. No packages or network access are needed.
// This checks the arithmetic of the bounds, not the underlying TC assertions.
import assert from "node:assert/strict";

function prime(p) {
  for (let d = 2; d * d <= p; ++d) if (p % d === 0) return false;
  return p >= 2;
}

function noCarry(n, p) {
  while (n > 0) {
    if (2 * (n % p) >= p) return false;
    n = Math.floor(n / p);
  }
  return true;
}

const report = { primes: 0, blocks: 0, exactBlocks: 0, entries: 0, equalBounds: 0, jumps: 0, finalExits: 0 };
for (let p = 3; p <= 97; p += 2) {
  if (!prime(p)) continue;
  ++report.primes;
  const modulus = BigInt(p);
  let central = 1n;
  let last = 0;
  let previous = null;
  for (let t = 0; t < 256; ++t) {
    ++report.blocks;
    const good = noCarry(t, p);
    if (good) ++report.exactBlocks;
    for (let j = 0; j < p; ++j) {
      ++report.entries;
      const m = p * t + j;
      // C(2m,m) exactly, independently of base-p expansion.
      if (m > 0) {
        const num = central * BigInt(4 * m - 2);
        assert.equal(num % BigInt(m), 0n);
        central = num / BigInt(m);
      }
      const live = central % modulus !== 0n;
      assert.equal(live, noCarry(m, p));
      if (live) last = m;
      const lower = 4 * last + 1;
      const upper = Math.min(4 * m + 1, 2 * p * (2 * t + 1) - 1);
      assert.ok(lower <= upper);
      assert.equal(lower === upper, good);
      if (lower === upper) ++report.equalBounds;
      if (good) assert.equal(lower, 4 * p * t + Math.min(4 * j + 1, 2 * p - 1));
      if (j === 0 && good && previous !== null) {
        assert.equal(lower - previous, 2 * p + 2);
        ++report.jumps;
      }
      previous = good ? lower : null;
    }
  }
  // The exit from block 255 goes one index beyond the enumerated range.
  if (previous !== null && noCarry(256, p)) {
    const m = 256 * p;
    const next = central * BigInt(4 * m - 2) / BigInt(m);
    assert.notEqual(next % modulus, 0n);
    assert.equal(4 * m + 1 - previous, 2 * p + 2);
    ++report.finalExits;
  }
}

assert.deepEqual(report, {
  primes: 24, blocks: 6144, exactBlocks: 2862, entries: 270848, equalBounds: 142478, jumps: 2662, finalExits: 11
});
console.log(JSON.stringify(report));
