"""Finite checks for four-main-v21.md. Run with python -I -B -S."""
from cmath import exp as cexp
from itertools import product
from math import ceil, exp, gcd, isqrt, pi

BLOCKS = [(4, 4, 1), (6, 10, 3), (8, 8, 1), (8, 10, 3), (10, 12, -5),
          (12, 16, 3), (14, 18, 5), (18, 20, 3), (20, 20, 3), (24, 24, 1)]


def factors(n):
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            v = 0
            while n % p == 0:
                n //= p
                v += 1
            yield p, v
    if n > 1:
        yield n, 1


def mu(n):
    ans = 1
    for _, v in factors(n):
        ans = 0 if v > 1 else -ans
    return ans


def gaussian(a, b, u, parity):
    """Compare direct unit frequencies to (F3) using two truncated grids."""
    assert gcd(a, b, u) == 1 and a % 2 == b % 2 == 0 and u % 2
    D = a * b - u * u
    R = (a + b) / 2
    h = R ** (-0.73)
    U, V = R * h**0.5, h**(-0.5)
    unit = [j for j in range(D) if gcd(j, D) == 1]
    phase = [cexp(2j * pi * t / D) for t in range(D)]
    # Direct sum. Group the physical vectors by their half norm.
    weight = [0.0] * D
    radius = ceil(8 * U)
    for x, y in product(range(-radius, radius + 1), repeat=2):
        if (x % 2, y % 2) == parity:
            m = (b*x*x - 2*u*x*y + a*y*y) // 2
            weight[m % D] += exp(-pi * (x*x + y*y) / U**2)
    direct = sum(abs(sum(z * phase[j*t % D] for t, z in enumerate(weight)) / D)**4
                 for j in unit) * D**2 / len(unit) / h**2
    # Dual sum. The Gaussian is its own Fourier transform. Convolve the
    # signed weights to form ordered column pairs, then use Ramanujan sums.
    dual = [0.0] * D
    radius = ceil(24 * V)
    for x, y in product(range(-radius, radius + 1), repeat=2):
        p, q = b*x - u*y, a*y - u*x
        sign = (-1)**(parity[0]*p + parity[1]*q)
        dual[(x*p + y*q) % D] += sign * exp(-pi * (p*p + q*q) * (U / (2*D))**2)
    pair = [sum(dual[t] * dual[k-t] for t in range(D)) for k in range(D)]
    divs = [d for d in range(1, D + 1) if D % d == 0]
    c = [sum(d * mu(D // d) for d in divs if k % d == 0) for k in range(D)]
    assert c[0] == len(unit)
    gram = sum(z * sum(w * c[t-k] for t, w in enumerate(pair)) for k, z in enumerate(pair))
    return abs(direct - gram * (R*R / D)**4 / (256 * V**4 * len(unit)))


def orthogonal_count(q):
    """Count primitive first rows exactly, with two choices of second row."""
    rows = 0
    for x in range(-q, q + 1):
        y = isqrt(q*q - x*x)
        if x*x + y*y == q*q and gcd(x, y) == 1:
            rows += 2 if y else 1
    expected = 8
    for p, _ in factors(q):
        expected *= 2 if p % 4 == 1 else 0
    assert 2 * rows == expected, (q, rows, expected)
    return 2 * rows


if __name__ == "__main__":
    errors = [gaussian(*block, eps) for block in BLOCKS for eps in product(range(2), repeat=2)]
    repeated = sum(any(v > 1 for _, v in factors(a*b - u*u)) for a, b, u in BLOCKS)
    assert max(errors) < 1e-11
    print(f"Gaussian checks: {len(errors)} ({4*repeated} with nonsquarefree D), max error < 1e-11")
    counts = [orthogonal_count(q) for q in range(1, 1025)]
    assert sum(counts) == 2584
    print(f"Orthogonal matrices through denominator 1024: {sum(counts)}")
    print(f"Partial Gaussian constant: {sum(n/(64*q*q) for q, n in enumerate(counts, 1)):.10f}")
