"""Count maximal-order types by supersingular j-invariants, for every p < 4096.

Run: python finite_type_counts.py
Output: generated/finite_type_counts.csv (or use --output PATH).
No manuscript code, class numbers or tables are inputs.
Use --check-points to check rational supersingular counts by point counting
for all 5 <= p <= 97 and the largest prime 4093.

Silverman, The Arithmetic of Elliptic Curves, V.3.1 and V.4.1:
the supersingular j-invariants lie in F_(p^2); for y^2=f(x) in odd
characteristic, supersingularity is detected by [x^(p-1)] f(x)^((p-1)/2).
Deuring's correspondence identifies Frobenius orbits on these j-invariants
with maximal-order types in the definite quaternion algebra of discriminant p.
See also Xiao--Zhou--Deng--Qu, arXiv:2203.02097, introduction.
"""

import argparse
import csv
from math import isqrt
from pathlib import Path

from audit_paths import GENERATED


def primes_below(limit):
    for n in range(2, limit):
        if all(n % d for d in range(2, isqrt(n) + 1)):
            yield n


def hasse_polynomial(p):
    # For n=(p-1)/2 take i factors of x^3, b factors of A*x and c
    # factors of B. To get degree p-1, b=2*n-3*i and c=2*i-n.
    # After removing common powers of A and B, the remaining homogeneous
    # polynomial dehomogenizes in T=B^2/A^3, in increasing powers of T.
    n = (p - 1) // 2
    lo = (n + 1) // 2
    hi = (2 * n) // 3
    factorial = [1]
    for i in range(1, n + 1):
        factorial.append(factorial[-1] * i % p)
    coeffs = []
    for i in range(lo, hi + 1):
        b, c = 2*n - 3*i, 2*i - n
        denominator = factorial[i] * factorial[b] * factorial[c] % p
        coeffs.append(factorial[n] * pow(denominator, -1, p) % p)
    # A=0 gives j=0, B=0 gives j=1728. All the factorials are units.
    special = int(2*n - 3*hi > 0) + int(2*lo - n > 0)
    return coeffs, special


def gcd_degree(f, g, p):
    f, g = f[:], g[:]
    while g:
        inv_leading = pow(g[-1], -1, p)
        while len(f) >= len(g):
            offset = len(f) - len(g)
            scale = f[-1] * inv_leading % p
            for i, coeff in enumerate(g):
                f[offset + i] = (f[offset + i] - scale * coeff) % p
            while f and f[-1] == 0:
                f.pop()
        f, g = g, f
    return len(f) - 1


def count_types(p):
    if p in (2, 3):
        # In characteristic 2, negation on a Weierstrass curve gives
        # nonzero geometric 2-torsion exactly when a1 != 0, and
        # j=a1^12/Delta. In characteristic 3, complete the square:
        # the Hasse coefficient is a2, and j=a2^6/Delta.
        return 1, 1, 1
    coeffs, special = hasse_polynomial(p)
    der = [i * coeffs[i] % p for i in range(1, len(coeffs))]
    assert coeffs[0] and coeffs[-1] and gcd_degree(coeffs, der, p) == 0
    # j=6912/(4+27*T) identifies finite nonzero T (away from the pole)
    # with the j-line minus 0,1728. Explicitly exclude the singular model.
    pole = -4 * pow(27, -1, p) % p
    descending = coeffs[::-1]
    rational = special
    for t in range(p):
        value = 0
        for coeff in descending:
            value = (value * t + coeff) % p
        if value == 0:
            assert t not in (0, pole)
            rational += 1
    geometric = len(coeffs) - 1 + special
    assert rational <= geometric and (geometric - rational) % 2 == 0
    types = rational + (geometric - rational) // 2
    return types, geometric, rational


def rational_by_point_count(p):
    squares = {x*x % p for x in range(1, p)}
    rational = 0
    for j in range(p):
        if j == 0:
            a, b = 0, 1
        elif j == 1728 % p:
            a, b = 1, 0
        else:
            k = j * pow(1728-j, -1, p) % p
            a, b = 3*k, 2*k
        # E: y^2=x^3+a*x+b has invariant j. The signed sum is the
        # negative of the Frobenius trace; divisibility by p detects SS.
        character_sum = 0
        for x in range(p):
            value = (x**3 + a*x + b) % p
            if value:
                character_sum += 1 if value in squares else -1
        rational += character_sum % p == 0
    return rational


def main(path, check_points):
    rows = [(p, *count_types(p)) for p in primes_below(4096)]
    if check_points:
        checked = [p for p, *_ in rows if 5 <= p <= 97 or p == 4093]
        for p, _, _, rational in rows:
            if p in checked:
                assert rational_by_point_count(p) == rational, p
        print(f"Rational j direct point counts agree at {len(checked)} characteristics")
    with path.open("w", encoding="ascii", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["p", "types", "supersingular_j", "fp_fixed"])
        writer.writerows(rows)
    types = sum(t for _, t, _, _ in rows)
    pairs = sum(t * (t - 1) // 2 for _, t, _, _ in rows)
    print(f"primes={len(rows)}, types={types}, unordered_pairs={pairs}")
    print(f"single-type primes: {[p for p, t, _, _ in rows if t == 1]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=GENERATED / "finite_type_counts.csv")
    parser.add_argument("--check-points", action="store_true")
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    main(args.output, args.check_points)
