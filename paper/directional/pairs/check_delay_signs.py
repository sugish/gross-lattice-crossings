"""Finite checks of the cubic progression and local sign factors. Python 3.9+."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def G(r):
    return 13*r**4 + 2*r*r - 3


def progression(r, t):
    m = r + t
    require(m % 4 == 0 and G(r) % 12 == 0, ("lift", r, t))
    q = G(r) // 12
    X = 3*q*q + m*q - (m//2)**2
    require(X % 4 == 3 and gcd(X, 4*q) == 1, ("primitive", r, t))
    return q, X


def check_images():
    pairs = 0
    for r in range(5, 201, 2):
        t = 1 if r % 4 == 3 else -1
        if (r-t) % 3 or any(r % i == 0 for i in range(2, isqrt(r)+1)):
            continue
        q, X = progression(r, t)
        for B in range(1, 97):
            g = gcd(q, B)
            counts = Counter((X - 4*q*j) % (4*B) for j in range(B))
            for c in range(4*B):
                expected = g if (X-c) % (4*g) == 0 else 0
                require(counts[c] == expected, ("image", r, B, c))
            pairs += 1
    print(f"Image and multiplicity verified for {pairs} pairs (r, B).")


def check_signs(primes):
    B = prod(primes)
    units = prod(l-1 for l in primes)
    patterns = list(product((-1, 1), repeat=len(primes)))
    base = units // len(patterns)
    roots = [sum(G(r) % l == 0 for r in range(1, l)) for l in primes]
    # Index the table by N. Discard residues with a zero Legendre symbol.
    squares = [{i*i % l for i in range(1, l)} for l in primes]
    table = [tuple(1 if -N % l in sq else -1 for l, sq in zip(primes, squares))
             if gcd(N, B) == 1 else None for N in range(B)]
    for t in (-1, 1):
        sums = Counter()
        # These lifts run through all units mod B and have r = t mod 3.
        # This finite local calculation does not require the lifts to be prime.
        for i in range(B):
            r = 12*i + 6 + t
            if gcd(r, B) != 1:
                continue
            q, X = progression(r, t)
            g = gcd(q, B)
            x, step = X % B, (4*q) % B
            direct = Counter(table[(x-step*j) % B] for j in range(B))
            for signs in patterns:
                F = prod(Fraction((1+s)*l, l-1) for l, s in zip(primes, signs)
                         if g % l == 0)
                require(direct[signs] == base*F, ("CRT", r, B, signs))
                sums[signs] += F
        for signs in patterns:
            expected = prod(1 + (Fraction((1+s)*l, l-1)-1)*Fraction(nu, l-1)
                            for l, s, nu in zip(primes, signs, roots))
            require(Fraction(sums[signs], units) == expected, ("mean", B, t, signs))
    print(f"B={B}, roots={roots}, both lifts, {len(patterns)} patterns verified.")


if __name__ == "__main__":
    check_images()
    for factors in [(5, 7, 11), (7, 13, 17), (31, 37), (5, 71)]:
        check_signs(factors)
