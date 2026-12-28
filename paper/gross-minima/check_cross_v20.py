"""Exact finite checks of (C1)–(C5). Only the Python standard library is used."""

from functools import cache
from itertools import product
from math import gcd


def check(value, expected):
    if value != expected:
        raise ArithmeticError((value, expected))


@cache
def jacobi(a, n):
    if n < 1 or n % 2 == 0:
        raise ValueError(n)
    result = 1
    p = 3
    while n > 1:
        while n % p == 0:
            result *= (pow(a, (p - 1) // 2, p) + 1) % p - 1
            n //= p
        p += 2
    return result


def gauss_phase(n):
    # Exponent of i in the classical normalized quadratic Gauss sum.
    return int(n % 4 == 3)


def full_sign():
    tested = 0
    for a, b, u in product(range(2, 42, 2), range(2, 42, 2), range(1, 41, 2)):
        D = a*b-u*u
        if D > 0 and gcd(a, u) == 1:
            check(jacobi(2*a, D), 1)
            tested += 1
    return tested


def check_gap(q, w, M, L):
    # w=q', L=M'. All unit phases are checked term by term.
    g = gcd(q, w)
    r, s = q // g, w // g
    c = r*s
    total, wrapped, shared = 0, 0, 0
    lifts = {}
    for j, b in product(range(q), range(w)):
        if gcd(j, q) != 1 or gcd(b, w) != 1:
            continue
        gap = j*w-b*q
        h = (gap+q*w//2) % (q*w)-q*w//2
        if h == 0:
            check((q, j), (w, b))
            continue
        wrapped += h != gap
        shared += gcd(g, h // g) > 1
        t = h // g
        check(g*t, h)
        check(gcd(t, c), 1)
        v = j*s % g
        check((v-t-b*r) % g, 0)
        lifts.setdefault(h, []).append(v)
        z = jacobi(j, q)*jacobi(b, w)
        old = (gauss_phase(q)-gauss_phase(w)+1-z) % 4
        z = jacobi(h, c)*jacobi(v*(v-t), g)
        new = (gauss_phase(c)+1-z) % 4
        check(old, new)
        # Compare additive phases over the common denominator q*w.
        delta = -M*pow(j, -1, q)*w + L*pow(b, -1, w)*q
        m = M*s*s+L*r*r
        A, B = M*s*pow(r, -1, g), L*r*pow(s, -1, g)
        other = (-m*pow(h, -1, c)*g*g
                 + (-A*pow(v, -1, g)+B*pow(v-t, -1, g))*g*c)
        check((delta-other) % (q*w), 0)
        # Signed reciprocal identity with the real phase retained.
        check((m*(pow(h, -1, c)*h + pow(c, -1, abs(h))*c - 1)) % (abs(h)*c), 0)
        odd, order = abs(h), 0
        while odd % 2 == 0:
            odd //= 2
            order += 1
        check(jacobi(h, c), jacobi(1 if h > 0 else -1, c)*jacobi(2, c)**order
              * (-1)**((c-1)//2*((odd-1)//2))*jacobi(c, odd))
        total += 1
    for h in range(-(q*w//2), q*w//2+1, 1):
        if h == 0 or h % g or gcd(h // g, c) != 1:
            continue
        expected = [v for v in range(g) if gcd(v*(v-h//g), g) == 1]
        check(sorted(lifts.get(h, [])), expected)
    return total, wrapped, shared


def local_trace(p):
    # Compare the direct local sum and the Salié evaluation as integral
    # polynomials at a primitive p-th root. Their difference vanishes iff
    # all coefficients are the same, by the p-th cyclotomic polynomial.
    for A, B, t in product(range(p), repeat=3):
        diff = [0]*p
        for v in range(p):
            if v and v != t:
                i = (-A*pow(v, -1, p)+B*pow(v-t, -1, p)) % p
                diff[i] += jacobi(v*(v-t), p)
        if t == 0:
            diff[0] -= p-1 if A == B else -1
        else:
            a, b = A*pow(t, -1, p) % p, B*pow(t, -1, p) % p
            diff[0] += 1
            if b:
                for y in range(p):
                    if (y*y-4*a*b) % p == 0:
                        for l in range(p):
                            diff[(l+y-a-b) % p] -= jacobi(l*b, p)
            else:
                for z in range(p):
                    diff[(a*z-a) % p] -= jacobi(z, p)
        check(len(set(diff)), 1)
    return p**3


if __name__ == "__main__":
    print("full signs", full_sign())
    moduli = (3, 5, 7, 11, 15, 21, 33, 35, 55, 105)
    cases = [check_gap(q, w, M, L)
             for q, w in product(moduli, repeat=2)
             for M, L in [(0, 0), (1, 2), (7+q, -5-w), (3*q, 5)]]
    print("terms, wrapped lifts, gcd(g,t)>1", tuple(map(sum, zip(*cases))))
    print("local traces", sum(map(local_trace, (3, 5, 7, 11, 13, 17))))
