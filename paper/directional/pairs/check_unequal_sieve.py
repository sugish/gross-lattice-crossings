"""Small checks for the arithmetic in unequal-sieve.md, using Python 3.8+."""

from cmath import exp
from itertools import combinations
from math import gcd, log, pi, sqrt

PRIMES = (3, 5, 7, 11, 13, 17, 19)


def require(condition, label, *parameters):
    if not condition:
        raise ArithmeticError(f"{label} failed at {parameters}")


def check_interval(r, i, lo, hi):
    """Compare the root parametrization with direct congruence testing."""
    m = r * r
    candidates = [w for w in range(lo + 1, hi) if w % r]
    roots = [w for w in candidates if w % 2 == i % 2]
    residues = [(-pow(4, -1, m) * (w * w + i)) % m for w in roots]
    require(len(set(residues)) == len(roots), "injectivity", r, i, lo, hi)
    # Check every n. The direct test does not impose parity in advance.
    direct = {n for n in range(m)
              if any((w * w + 4 * n + i) % (4 * m) == 0 for w in candidates)}
    require(direct == set(residues), "residues", r, i, lo, hi)
    require(abs(2 * len(direct) - (hi - lo)) <= 2 * r, "mean", r, i, lo, hi)

    # Numerical checks of normalized Parseval and the size in (3).
    phases = [exp(-2j * pi * n / m) for n in range(m)]
    coefficients = [abs(sum(phases[(j * n) % m] for n in residues)) / m
                    for j in range(m)]
    require(abs(sum(b * b for b in coefficients) - len(direct) / m) < 1e-9,
            "Parseval", r, i, lo, hi)
    for j in range(1, m):
        bound = (2 + 2 * log(m)) * sqrt(gcd(j, m)) / r
        require(coefficients[j] <= bound + 1e-9, "Fourier", r, i, lo, hi, j)
    return m, m - 1


def check_frequencies(r, s):
    """Check all nonconstant frequencies, including unreduced ones."""
    modulus = r * r * s * s
    seen = set()
    for j in range(1, r * r):
        for k in range(1, s * s):
            a = (j * s * s - k * r * r) % modulus
            require(a and a not in seen, "CRT distinctness", r, s, j, k)
            require(gcd(a, modulus) == gcd(j, r * r) * gcd(k, s * s),
                    "CRT divisors", r, s, j, k)
            seen.add(a)
    return len(seen)


if __name__ == "__main__":
    classes = frequencies = 0
    for r in PRIMES:
        m = r * r
        for i in (0, 3):
            for lo, hi in ((0, m), (m // 2, m), (m // 3, 2 * m // 3)):
                count, nonzero = check_interval(r, i, lo, hi)
                classes += count
                frequencies += nonzero
    differences = sum(check_frequencies(r, s) for r, s in combinations(PRIMES, 2))
    print(f"{classes} residue checks, {frequencies} nonconstant Fourier checks, "
          f"{differences} CRT frequency differences")
