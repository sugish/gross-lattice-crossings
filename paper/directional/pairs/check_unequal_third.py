"""Integer certificates for the upper curve. Python 3.9+, no dependencies."""

from collections import Counter
from math import gcd, isqrt

from check_unequal_second import check, mul, prime, trim

# Ascending coefficients of 48 P.
F = [81, -36, -80, 8, -438, 52, 52, 0, 169]


def rem(a, b):
    a = trim([x % 7 for x in a])
    inverse = pow(b[-1], -1, 7)
    while len(a) >= len(b):
        shift = len(a)-len(b)
        v = a[-1]*inverse % 7
        for i, x in enumerate(b):
            a[shift+i] = (a[shift+i]-v*x) % 7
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


def formulas(n):
    r = 48*n+7
    k = r*r
    d = (13*k*k+2*k-3)//3
    e = d-8
    u = d//2-r-1
    p = (d*e-u*u)//4
    check(d*e-u*u == 4*p)
    check(48*p == sum(x*r**i for i, x in enumerate(F)))
    return r, k, d, e, u, p


def polynomial_checks():
    values = [formulas(n) for n in range(9)]
    check(gcd(*(row[0]*row[-1] for row in values[:2])) == 1)
    check(F[-1] % 7 != 0 and power(7**8) == [0, 1])
    b = power(7**4)
    check(b == [6, 3, 6, 3, 2, 0, 1, 4])
    b[1] -= 1
    a = F
    while b:
        a, b = b, rem(a, b)
    check(len(a) == 1)
    print("degree 8 irreducible modulo 7, product fixed divisor 1")


def primitive_counts(p, k, d, t, e, a, w, limit):
    # Plane Gram [[d,t],[t,e]], label (a,w), completion parameter k.
    det = d*e-t*t
    check(det == 4*p*k and d > 0)
    check((a*a+e) % (4*k) == (w*w+d) % (4*k) == (a*w-t) % (2*k) == 0)
    result = Counter()
    bz = isqrt(k*limit//p)
    for z in range(-bz, bz+1):
        # After multiplying the norm by (2k)^2 the plane coordinates
        # are X=2kx-az and Y=2ky-wz. Bound them using the inverse Gram.
        available = 4*k*k*limit - 4*k*p*z*z
        bx, by = isqrt(e*available//det), isqrt(d*available//det)
        for x in range(-((bx-a*z)//(2*k)), (bx+a*z)//(2*k)+1):
            X = 2*k*x-a*z
            for y in range(-((by-w*z)//(2*k)), (by+w*z)//(2*k)+1):
                if gcd(x, y, z) != 1:
                    continue
                Y = 2*k*y-w*z
                value, rest = divmod(d*X*X+2*t*X*Y+e*Y*Y+4*k*p*z*z,
                                     4*k*k)
                check(rest == 0 and value > 0)
                if value <= limit:
                    result[value] += 1
    return result


def example():
    r, k, d, e, u, p = formulas(0)
    check(prime(r) and prime(p) and p == 20420627)
    limit = k*e
    a, w = 3*r*(r+1)//2, k-1
    x = primitive_counts(p, k, d, r*u, k*e, a, w, limit)
    y = primitive_counts(p, 1, d, u, e, 0, 0, limit)
    check((min(x), min(y)) == (d, e))
    first = min(x-y)
    check((first, x[first], y[first]) == (510695, 2, 0))
    check(12*first == 12*k*d-10*r**3-93*k-8*r+15)
    check((limit, x[limit], y[limit]) == (510972, 2, 0))
    print(f"r = {r}, p = {p}, minima = {d}, {e}")
    print(f"first X excess = {first} (2 versus 0), plane obstruction = {limit}")


if __name__ == "__main__":
    polynomial_checks()
    example()
