"""Last positive prime-prefix scores, using exact integer products only.

Run python -B -O paper/directional/pairs/check_poisson_score.py.
For a prime list starting at 2 or 3 and w = 2**(r-1), compare
exp(S_m) = product_{i=1}^m (p_i+w)/(2*p_i) with 1. This checks the
score alone. It computes no finite probability or factorial moment.
"""

from math import isqrt


# Each pair gives the last m with S_m > 0, first for all primes, then odd.
EXPECTED = ((110, 102), (195, 186), (346, 335), (618, 605), (1110, 1096),
            (2010, 1994), (3663, 3647), (6723, 6705), (12413, 12393))


def primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            for j in range(p*p, limit + 1, p):
                sieve[j] = 0
    return [p for p in range(2, limit + 1) if sieve[p]]


def last_positive(r, ps):
    w = 1 << (r-1)
    a = b = 1
    for m, p in enumerate(ps):  # m primes already multiplied
        c, d = a * (p+w), b * (2*p)
        if c <= d:
            # Every subsequent multiplier is < 1 as primes increase.
            if not (m > 0 and a > b and c < d and p > w):
                raise ArithmeticError("expected a strict crossing", r, ps[0], m)
            return m, ps[m-1], p
        a, b = c, d
    raise ArithmeticError("increase sieve limit", r, ps[0])


def verify():
    ps = primes(140000)
    print("r  first_prime  last_m  p_m  p_(m+1)  sign_m  sign_(m+1)")
    for r, row in enumerate(EXPECTED, 8):
        for start, expected in enumerate(row):
            m, p0, p1 = last_positive(r, ps[start:])
            if m != expected:
                raise ArithmeticError("last positive prefix", r, ps[start], m)
            print(r, ps[start], m, p0, p1, "+", "-")


if __name__ == "__main__":
    verify()
