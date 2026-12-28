"""Exact finite checks of (T5) for incomplete quadratic sums.

Run python -I -B paper/gross-minima/check_fourth_v20.py from the repo root.
The phase calculation keeps the original modulus and includes j = 0.
Only the independent square-sum count reduces d by gcd(m, d).
"""

from collections import Counter
from functools import cache
from math import gcd


def divide_monic(poly, divisor):
    """Exact Euclidean division in Z[X], coefficients in ascending order."""
    remainder = list(poly)
    quotient = [0] * (len(poly) - len(divisor) + 1)
    for i in reversed(range(len(quotient))):
        top = remainder[i + len(divisor) - 1]
        quotient[i] = top
        if top:
            for k, coefficient in enumerate(divisor):
                remainder[i + k] -= top * coefficient
    return quotient, remainder[:len(divisor) - 1]


@cache
def cyclotomic(d):
    poly = [-1] + [0] * (d - 1) + [1]
    for k in range(1, d):
        if d % k == 0:
            poly, rem = divide_monic(poly, cyclotomic(k))
            if any(rem):
                raise ArithmeticError(("cyclotomic division", d, k))
    return poly


def fourth_moment(d, m, U):
    """Evaluate the sum over j of |sum_u exp(2 pi i m j u^2/d)|^4."""
    squares = [m * u * u for u in range(1, U + 1)]
    # |S_j|^2 has these multiplicities at powers of exp(2 pi i j/d).
    diffs = Counter((a - b) % d for a in squares for b in squares)
    # Multiply by the conjugate to form |S_j|^4.
    phases = [0] * d
    for a, ca in diffs.items():
        for b, cb in diffs.items():
            phases[(a - b) % d] += ca * cb
    # Sum the powers over all j before evaluating at a primitive d-th root.
    poly = [0] * d
    for k, count in enumerate(phases):
        if count:
            for j in range(d):
                poly[(j * k) % d] += count
    if sum(poly) != d * U**4:
        raise ArithmeticError(("phase mass", d, m, U))
    _, rem = divide_monic(poly, cyclotomic(d))
    if any(rem[1:]):
        raise ArithmeticError(("nonconstant remainder", d, m, U))
    return rem[0]


def congruence_count(d, m, U):
    """Count ordered quadruples by equal residues of x^2+y^2."""
    q = d // gcd(m, d)
    residues = Counter((x*x + y*y) % q
                       for x in range(1, U + 1) for y in range(1, U + 1))
    return sum(c*c for c in residues.values())


def cases():
    for d in range(1, 25):
        for m in range(d):
            for U in range(1, 12):
                yield d, m, U
    for d in (25, 27, 32, 45, 49, 63, 64, 81, 99, 125, 128, 169, 225, 243, 256, 257):
        for m in (-3, -1, 1, 3, 5, 7, 11, 13, d, d + 2):
            for U in (3, 7, 9, 12, 16, 19):
                yield d, m, U
    # Large original and reduced moduli, including different wrap regimes.
    yield 511, 1, 16
    yield 675, 3, 14
    yield 729, -3, 11


def main():
    total = shared = large = both = 0
    for d, m, U in cases():
        lhs = fourth_moment(d, m, U)
        rhs = d * congruence_count(d, m, U)
        if lhs != rhs:
            raise ArithmeticError(("T5", d, m, U, lhs, rhs))
        g = gcd(m, d)
        total += 1
        shared += 1 < g < d
        large += d > U**2
        both += 1 < g < d and d // g > U**2
        if d in (511, 675, 729):
            print(f"d={d}, m={m}, U={U}, reduced={d//g}, LHS=RHS={lhs}")
    print(f"T5 verified exactly in {total} cases")
    print(f"1 < gcd(m,d) < d in {shared} cases, d > U^2 in {large} cases")
    print(f"proper common factor and d/gcd(m,d) > U^2 in {both} cases")


if __name__ == "__main__":
    main()
