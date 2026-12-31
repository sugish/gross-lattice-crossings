// Run with node paper/check-lens-sylow-v39.mjs [limit].
// Direct checks of the arithmetic in LensSylow39. No topological input.
import assert from 'node:assert/strict'

const limit = Number(process.argv[2] ?? 512)
assert(Number.isInteger(limit) && limit >= 2 && limit <= 4096,
  'Choose an integer limit between 2 and 4096')

function prime(n) {
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false
  return n >= 2
}

function valuation(x, p) {
  let v = 0
  const base = BigInt(p)
  while (x % base === 0n) {
    x /= base
    v++
  }
  return v
}

const powers = new Map()
for (let p = 2; p <= limit; p++) {
  if (!prime(p)) continue
  for (let a = 1, N = p; N <= limit; a++, N *= p) powers.set(N, [p, a])
}

const components = Array.from({length: limit + 1}, (_, N) => {
  const factors = []
  for (let p = 2; p <= N; p++) {
    if (N % p === 0 && prime(p)) factors.push([p, valuation(BigInt(N), p)])
  }
  return factors
})

const stats = { limit, allFirstShifts: 0, pairs: 0, exceptions: 0, firstShifts: 0, valuations: 0, oneCarry: 0 }
// Pascal addition computes C(m + ell, m) for 0 <= ell <= limit + 1.
// Include ell = m + 1 so the first witness is observed even at exceptions.
const row = Array(limit + 2).fill(1n)
for (let m = 0; m <= limit; m++) {
  if (m > 0) for (let ell = 1; ell < row.length; ell++) row[ell] += row[ell - 1]
  const order = new Map()
  for (const [N, [p, a]] of powers) {
    if (a === 1) order.set(p, valuation(BigInt(m + 1), N))
  }
  for (let N = 2; N <= limit; N++) {
    let first = 1
    const modulus = BigInt(N)
    while (first <= m + 1 && row[first] % modulus === 0n) first++
    const where = `m=${m}, N=${N}`
    if (m > 0) {
      let power = N
      while (power < m + 1) power *= N
      assert.equal(first > m, prime(N) && power === m + 1, where)
      stats.pairs++
      if (first > m) stats.exceptions++
    }
    let delta = Infinity
    for (const [p, a] of components[N]) delta = Math.min(delta, p ** Math.max(0, order.get(p) + 1 - a))
    assert.equal(first, delta, where)
    assert.equal((m + 1) % first, 0, where)
    stats.allFirstShifts++
    if (!powers.has(N)) continue
    const [p, a] = powers.get(N)
    const v = valuation(BigInt(m + 1), p)
    assert.equal(first, p ** Math.max(0, v + 1 - a), where)
    assert.equal((m + 1) % first, 0, where)
    stats.firstShifts++
    if (a !== 1) continue
    for (let ell = 1; ell <= p ** v; ell++) {
      assert.equal(valuation(row[ell], p) + valuation(BigInt(ell), p),
        v, `${where}, ell=${ell}`)
      stats.valuations++
    }
    if (m > 0 && p ** v === m + 1) {
      assert.equal(valuation(row[(m + 1) / p], p), 1, where)
      stats.oneCarry++
    }
  }
}
console.log(stats)
