"""Second fourth-order value and local checks. Python 3.9+, no dependencies."""

from math import gcd

from check_unequal_second import check, mul, prime, trim
from check_unequal_third import primitive_counts

# Ascending coefficients of F_{-1,4}=48 P_{-1,4}.
F = [57, 12, -64, 8, -334, 52, 52, 0, 169]


def rem(a, b):
    a = trim([x % 5 for x in a])
    inverse = pow(b[-1], -1, 5)
    while len(a) >= len(b):
        shift = len(a)-len(b)
        v = a[-1]*inverse % 5
        for i, x in enumerate(b):
            a[shift+i] = (a[shift+i]-v*x) % 5
        trim(a)
    return a


def power(n):
    a, b = [0, 1], [1]
    while n:
        if n % 2:
            b = rem(mul(a, b), F)
        a = rem(mul(a, a), F)
        n //= 2
    return b


def f(r, t, D):
    g = 13*r**4+2*r*r-3
    return g*g+4*(r+t-D)*g-12*(r+t)**2


def local_checks():
    for t in (-1, 1):
        # The difference is affine in D. Two inputs verify the identity.
        for D in (0, 1):
            check(f(1, t, D)-f(-1, t, D) == 48*(2-t) in (48, 144))
        a = 31 if t == 1 else 5
        check((a+t) % 4 == 0 and gcd(a, 6) == 1)
        v, rest = divmod(13*a**4+2*a*a-3, 12)
        w = (a+t)//2
        check(rest == 0 and (v, w) == ((1000641, 16) if t == 1 else (681, 2)))
        # D modulo 12 covers the allowed residues at 2 and 3.
        for D in (4, 8, 12):
            p = 3*v*v+(a+t-D)*v-w*w
            check(f(a, t, D) == 48*p and gcd(p, 6) == 1)
        for ell in (5, 7):
            for D in range(ell):
                check(any(f(r, t, D) % ell for r in (1, -1)))
    print("all branches: small-prime checks at 2, 3, 5, 7 passed")


def formulas(n):
    r = 48*n+17
    k = r*r
    d = (13*k*k+2*k-3)//3
    e = d-4
    u = d//2-r+1
    p = (d*e-u*u)//4
    check(d*e-u*u == 4*p)
    check(48*p == f(r, -1, 4) == sum(x*r**i for i, x in enumerate(F)))
    return r, k, d, e, u, p


def polynomial_checks():
    values = [formulas(n) for n in range(9)]
    check(gcd(*(row[0]*row[-1] for row in values[:2])) == 1)
    check(F[-1] % 5 != 0 and power(5**8) == [0, 1])
    b = power(5**4)
    check(b == [0, 4, 1, 3, 3, 4, 0, 2])
    b[1] -= 1
    a = F
    while b:
        a, b = b, rem(a, b)
    check(len(a) == 1)
    print("degree 8 irreducible modulo 5, product fixed divisor 1")


def example():
    r, k, d, e, u, p = formulas(0)
    check(prime(r) and prime(p) and p == 24587585807)
    limit = k*e
    a, w = r*(r-1)//2, k-1
    x = primitive_counts(p, k, d, r*u, k*e, a, w, limit)
    y = primitive_counts(p, 1, d, u, e, 0, 0, limit)
    check((min(x), min(y)) == (d, e) == (362116, 362112))
    first = min(x-y)
    check((first, x[first], y[first]) == (104645679, 2, 0))
    check(12*first == 12*k*d-10*r**3-73*k+4*r+19)
    check((limit, x[limit], y[limit]) == (104650368, 2, 0))
    print(f"r = {r}, p = {p}, minima = {d}, {e}")
    print(f"first X excess = {first} (2 versus 0), plane obstruction = {limit}")


if __name__ == "__main__":
    local_checks()
    polynomial_checks()
    example()
