// Run with node paper/check-lens-tails-v42.mjs. No external dependencies.
// Direct Pascal residues versus the period and the prime-power mean formula.
import assert from 'node:assert/strict'

const M = 512
function factor(N) {
  const out = []
  for (let p = 2; p <= N; ++p) {
    let a = 0
    while (N % p === 0) {
      N /= p
      ++a
    }
    if (a > 0) out.push([p, a])
  }
  return out
}

const stats = {M, orders: 0, shifts: 0, tails: 0, mixedPrefixes: 0, primePowerSums: 0}
for (let N = 2; N <= 256; ++N) {
  const factors = factor(N)
  ++stats.orders
  // row[j] is binomial(m+j,m) modulo N.
  const row = new Uint16Array(M + 1).fill(1)
  const histogram = new Uint16Array(M + 1)
  const sums = [0]
  for (let m = 0; m < M; ++m) {
    if (m > 0) {
      for (let j = 1; j <= M; ++j) row[j] = (row[j] + row[j-1]) % N
    }
    let shift = 1
    while (shift <= M && row[shift] === 0) ++shift
    assert(shift <= m + 1)
    ++stats.shifts
    ++histogram[shift]
    sums.push(sums[m] + shift)
    if (factors.length >= 2) {
      assert(sums[m+1] <= 2*(m+1))
      ++stats.mixedPrefixes
    }
  }
  let count = 0
  for (let k = M; k >= 2; --k) {
    count += histogram[k]
    let period = 1n
    for (const [p, a] of factors) {
      let u = 1
      while (u < k) u *= p
      period *= BigInt(u) * BigInt(p) ** BigInt(a-1)
    }
    assert.equal(BigInt(count), BigInt(M) / period, 'N=' + N + ', k=' + k)
    ++stats.tails
  }
  if (factors.length === 1) {
    const [[p, a]] = factors
    for (let t = a, L = N; L <= M; ++t, L *= p) {
      assert.equal(sums[L], L + (p-1)*p**(t-a)*(t-a+1))
      ++stats.primePowerSums
    }
  }
}
console.log(stats)
