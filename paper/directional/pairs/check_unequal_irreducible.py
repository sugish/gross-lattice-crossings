"""Exact certificates for the octics in the fourth term. Python 3.9+."""

from fractions import Fraction as Q
from math import isqrt


def check(test):
    if not test:
        raise ArithmeticError("certificate mismatch")


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def octic(D, t):
    # Ascending coefficients of G^2 + 4(X+t-D)G - 12(X+t)^2.
    return [12*D-12*t-3, -12-24*t, -24+8*(t-D), 8,
            -74+52*(t-D), 52, 52, 0, 169]


def check_expansion():
    # Degree <=8 in X and affine in D at each sign.
    for t in (-1, 1):
        for D in (0, 1):
            for x in range(9):
                g = 13*x**4 + 2*x*x - 3
                value = sum(c*x**j for j, c in enumerate(octic(D, t)))
                check(value == g*g + 4*(x+t-D)*g - 12*(x+t)**2)
    check(sum(octic(4, 1)) == 0)


def certified(D, t, q):
    inv = pow(169, -1, q)
    f = [(v*inv) % q for v in octic(D, t)]

    def mul_mod(b, c):
        z = [0]*15
        for i, v in enumerate(b):
            for j, w in enumerate(c):
                z[i+j] += v*w
        for i in range(14, 7, -1):
            x = z[i] % q
            for j in range(8):
                z[i-8+j] -= x*f[j]
        return trim([v % q for v in z[:8]])

    def x_power(n):
        b, c = [0, 1], [1]
        while n:
            if n % 2:
                c = mul_mod(b, c)
            b = mul_mod(b, b)
            n //= 2
        return c

    # gcd(f, X^(q^4)-X), then X^(q^8) mod f.
    a = f.copy()
    b = x_power(q**4)
    b.extend([0]*(8-len(b)))
    b[1] = (b[1]-1) % q
    trim(b)
    while b:
        inv = pow(b[-1], -1, q)
        while len(a) >= len(b):
            offset = len(a)-len(b)
            scale = a[-1]*inv % q
            for j, v in enumerate(b):
                a[offset+j] = (a[offset+j] - scale*v) % q
            trim(a)
        a, b = b, a
    return len(a) == 1 and x_power(q**8) == [0, 1]


def cover():
    pending = {(D, t) for D in range(4, 30000, 4) for t in (-1, 1)}
    pending.remove((4, 1))
    total = len(pending)
    check(total == 14997)
    for q in range(5, 422):
        if q == 13 or not prime(q):
            continue
        classes = {(D % q, t) for D, t in pending}
        good = {(D, t) for D, t in classes if certified(D, t, q)}
        pending = {(D, t) for D, t in pending if (D % q, t) not in good}
        if not pending:
            break
    check(not pending)
    print(f"{total} octics certified, largest prime used = {q}")


def separation():
    # Enclose a and b^2 as the positive roots of increasing polynomials.
    a0, a1 = Q(639985, 10**6), Q(639986, 10**6)
    v0, v1 = Q(563427, 10**6), Q(563428, 10**6)
    check(13*a0**4+2*a0**2 < 3 < 13*a1**4+2*a1**2)
    check(13*v0**2-2*v0 < 3 < 13*v1**2-2*v1)
    intervals = [(12*(1-a1)**2, 12*(1-a0)**2),
                 (12*(1+a0)**2, 12*(1+a1)**2),
                 (144*(1-a1**2)**2, 144*(1-a0**2)**2),
                 (144*(1+v0)**2, 144*(1+v1)**2)]
    divisors = {2**i*3**j*13**k
                for i in range(13) for j in range(7) for k in range(7)}
    check(len(divisors) == 637)
    for c in (1, 13, 169):
        for lo, hi in intervals:
            for n in divisors:
                check(400*n < 399*c**4*lo or 400*n > 401*c**4*hi)
    print("637 divisors separated from all 12 centers by more than 1/400")

    # Losses and unbalanced cases at the endpoint D=30000.
    D = 30000
    eps = Q(1, 1800)
    check(Q(16, D) < eps and 14**4 > D and Q(33, 2*D) < eps)
    check((1+eps)**4 < Q(401, 400))
    check((1+eps)*3*(1+a1)**2 < Q(82, 10))
    check((1+eps)*3*(1+v1) < Q(48, 10))
    check((1+eps)*3*(1-a0)**2 < Q(4, 10))
    bounds = [Q(n, 10) for n in (82, 48, 48, 4)]
    product = Q(1)
    for s, bound in enumerate(bounds, 1):
        product *= bound
        check(product * Q(41, 10)**(s-1) / D < Q(2**(2*s-1), 169))
    print("unbalanced cases excluded at D >= 30000")


if __name__ == "__main__":
    check_expansion()
    cover()
    separation()
