"""Replay the finite local checks in sections 3 and 5 of the coefficient sieve.

Run python3 -B -O paper/directional/pairs/check_prime_values_v15.py.
These tests do not certify the analytic estimates or primality of outputs.
"""

from fractions import Fraction
from math import comb, gcd, isqrt


def require(test, *case):
    if not test:
        raise ArithmeticError(*case)


def g(x):
    return 13*x**4 + 2*x*x - 3


def f(x, t, j):
    return g(x)**2 + 4*(x + t - 4*j)*g(x) - 12*(x + t)**2


def evaluate(poly, x):
    return sum(a*x**i for i, a in enumerate(poly))


def fifth_power(remainder, q):
    # Frobenius in F_5[T], then long division by the nonmonic septic.
    poly = [0]*31
    for i, a in enumerate(remainder):
        poly[5*i] = a
    for k in range(30, 6, -1):
        c = poly[k]*pow(q[-1], -1, 5) % 5
        for i, a in enumerate(q):
            poly[k-7+i] = (poly[k-7+i] - c*a) % 5
        require(poly[k] == 0, k)
    return poly[:7]


def factorization(t, j, a, q):
    c = t - 4*j
    octic = [48*j - 12*t - 3, -12 - 24*t, 8*c - 24, 8,
             52*c - 74, 52, 52, 0, 169]
    # Nine distinct integer values determine the octic before reduction.
    for x in range(-4, 5):
        require(evaluate(octic, x) == f(x, t, j), t, j, x)
    product = [(x - a*y) % 5 for x, y in zip([0] + q, q + [0])]
    require(product == [b % 5 for b in octic], t, j, product)
    require(all(evaluate(q, x) % 5 for x in range(5)), q)
    x = [0, 1, 0, 0, 0, 0, 0]
    h = x
    for _ in range(7):
        h = fifth_power(h, q)
    require(h == x, t, j, h)
    print(f"t={t:+d}, j={j}: mod 5 factors of degrees 1 and 7, root {a}")


def local_tests():
    total = 0
    for t, r in ((1, 31), (-1, 5)):
        require(r % 4 == -t % 4 and gcd(r, 288) == 1, t, r)
        for j in range(6):
            n, rem = divmod(f(r, t, j), 48)
            require(rem == 0 and gcd(n, 6) == 1, t, j, r)
        for p in range(5, 102):
            if any(p % d == 0 for d in range(2, isqrt(p)+1)):
                continue
            units = range(1, p)
            rho = sum(g(v) % p == 0 for v in units)
            roots = [sum(f(v, t, j) % p == 0 for v in units) for j in range(p)]
            require(sum(roots) == p-1-rho and max(roots) < p-1, p, t)
            require(rho <= 4 and max(roots) <= 8, p, t)
            for k in range(1, 5):
                failure = 1 - sum(Fraction(p-1-h, p-1)**k for h in roots)/p
                error = Fraction(k, p) - failure
                require(0 <= error <= Fraction(4*k + 8*comb(k, 2), p*(p-1)), p, t, k)
                total += 1
    print(f"{total} local averages checked for primes 5 through 101 and k=1,...,4")


if __name__ == "__main__":
    require(f(1, 1, 1) == 0, "excluded specialization")
    factorization(1, 6, 1, [2, 3, 1, 3, 3, 1, 4, 4])
    factorization(-1, 3, 2, [1, 2, 0, 1, 3, 3, 3, 4])
    local_tests()
