"""Exact checks for the secondary construction. Standard library only."""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt


def check(test):
    if not test:
        raise ArithmeticError("certificate mismatch")


def prime(n):
    return n >= 2 and all(n % m for m in range(2, isqrt(n) + 1))


# Coefficients in ascending order, reduced only inside rem().
F = [21, -24, -68, 16, -126, 104, 52, 0, 169]


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def mul(a, b):
    c = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def rem(a, b):
    a = trim([x % 19 for x in a])
    inverse = pow(b[-1], -1, 19)
    while len(a) >= len(b):
        offset = len(a) - len(b)
        v = a[-1]*inverse % 19
        for i, x in enumerate(b):
            a[offset+i] = (a[offset+i] - v*x) % 19
        trim(a)
    return a


def x_power(n):
    a, b = [0, 1], [1]
    while n:
        if n % 2:
            b = rem(mul(a, b), F)
        a = rem(mul(a, a), F)
        n //= 2
    return b


def formulas(n):
    r = 48*n + 41
    k = r*r
    b = (4*k-1)//3
    check(3*b == 4*k-1)
    d = 4*k*b-(k-1)**2
    e = d-1
    u = d//2 - 2*r
    p = (d*e-u*u)//4
    check(d*e-u*u == 4*p)
    check(48*p == sum(x*r**i for i, x in enumerate(F)))
    return r, k, b, d, e, u, p


def polynomial_checks():
    # Degree eight. Nine distinct evaluations also check the expansion.
    values = [formulas(n) for n in range(9)]
    check(gcd(*(row[0]*row[-1] for row in values[:2])) == 1)
    check(F[-1] % 19 != 0 and x_power(19**8) == [0, 1])
    b = x_power(19**4)
    check(b == [5, 1, 13, 0, 6, 14, 8, 10])
    b[1] -= 1
    a = F
    while b:
        a, b = b, rem(a, b)
    check(len(a) == 1)
    print("degree 8 irreducible modulo 19, product fixed divisor 1")


def plane_counts(d, t, e, limit):
    # Diagonal entries of the inverse Gram matrix bound each coordinate.
    det = d*e-t*t
    bx, by = isqrt(limit*e//det), isqrt(limit*d//det)
    result = Counter()
    for x in range(-bx, bx+1):
        for y in range(-by, by+1):
            value = d*x*x + 2*t*x*y + e*y*y
            if value <= limit and gcd(x, y) == 1:
                result[value] += 1
    return result


def example():
    r, k, b, d, e, u, p = formulas(0)
    check(prime(p) and prime(r) and p == 28118980481843)
    check(d % 4 == u % 2 == (e+1) % 4 == 0)
    a, W = r*(r+1)//2, k-1
    check((a*a+k*e) % (4*k) == (W*W+d) % (4*k) == 0)
    check((a*W-r*u) % (2*k) == 0)
    h = k*e

    # Minimize the third layer by direct integer rounding on each slice.
    # For z=1, y=0 has the smallest transverse cost. Every y outside
    # {-1,0,1} costs at least as much transversely as y=1.
    def layer(y):
        theta = Fraction(a, 2*k) - Fraction(r*u, d)*(y-Fraction(W, 2*k))
        minimum = min(theta % 1, -theta % 1)
        transverse = Fraction(p, k) + Fraction(p*(2*k*y-W)**2, k*d)
        return transverse, transverse+d*minimum*minimum

    L = min(layer(y)[1] for y in (-1, 0, 1))
    check(layer(1)[0] > L and Fraction(4*p, k) > L and p > L)
    check(L == h+(2*r-1)*b == 20585847044)

    x = plane_counts(d, r*u, k*e, h)
    y = plane_counts(d, u, e, h)
    check((min(x), min(y)) == (d, e))
    check(x-y == Counter({h: 2}) and y[h] == 0)
    check(h == 20585665523)
    print(f"r = {r}, p = {p}, minima = {d}, {e}")
    print(f"first X excess = {h} (2 versus 0), first X off-plane norm = {L}")


if __name__ == "__main__":
    polynomial_checks()
    example()
