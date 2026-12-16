"""Enclose the mean common critical shift and its k=6 share, using integers."""
from fractions import Fraction
from math import isqrt

BOUND = 1_000_000
SCALE = 10**36


def ceil_div(n, d):
    return -((-n) // d)


def odd_primes(n):
    ok = bytearray(b"\x01") * (n + 1)
    for q in range(2, isqrt(n) + 1):
        if ok[q]:
            ok[q*q::q] = bytes((n - q*q) // q + 1)
    return (q for q in range(3, n + 1, 2) if ok[q])


def products(n):
    # Endpoint integers represent multiples of 1/SCALE.
    lo = [SCALE, SCALE]
    hi = lo.copy()
    for q in odd_primes(n):
        d = q*q * (q*q + 1)
        for i in (0, 1):
            lo[i] += lo[i] * (i + 1) // d
            hi[i] += ceil_div(hi[i] * (i + 1), d)
    # Sum over all integers beyond n of t/m^4 is <= t/(3n^3).
    # Product <= exp(sum) <= 1/(1-sum).
    for i in (0, 1):
        hi[i] = ceil_div(hi[i] * 3*n**3, 3*n**3 - (i + 1))
    return [(Fraction(a, SCALE), Fraction(b, SCALE)) for a, b in zip(lo, hi)]


def atan_reciprocal(d):
    # Partial sums ending in a negative and a positive term.
    lower = sum(Fraction((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(32))
    return lower, lower + Fraction(1, 65 * d**65)


def show(label, lower, upper, places):
    base = 10**places
    a, b = int(lower * base), -((-upper * base) // 1)
    if not 0 < lower <= upper or b - a > 2 or not a < lower * base <= upper * base < b:
        raise ArithmeticError((label, lower, upper))

    def decimal(t):
        return f"{t // base}.{t % base:0{places}d}"

    print(f"{decimal(a)} < {label} < {decimal(b)}")


def main():
    # Machin's identity, pi = 16 atan(1/5) - 4 atan(1/239).
    a, b = atan_reciprocal(5)
    c, d = atan_reciprocal(239)
    pi_lo, pi_hi = 16*a - 4*d, 16*b - 4*c
    (a, b), (c, d) = products(BOUND)
    x = 3 * (11*c - 21*b + 10) / 10
    y = 3 * (11*d - 21*a + 10) / 10
    if not 0 < x < y:
        raise ArithmeticError("Invalid product interval")
    show("mean", pi_lo*x, pi_hi*y, 16)
    show("k=6 share", 1/(324*y), 1/(324*x), 14)


if __name__ == "__main__":
    main()
