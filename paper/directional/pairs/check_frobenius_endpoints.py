"""Exact endpoint checks for Theorem A. Run alongside check_frobenius_tail.py."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
from sys import argv

from check_frobenius_tail import check, jordan, last_missing, profile


def strict(n, q):
    values = []
    cache = {}
    for a in product(range(1, q+1), repeat=n):
        if gcd(*a, q) == 1:
            b = tuple(sorted(a))
            if b not in cache:
                cache[b] = Fraction(last_missing(b, q)**n, q*prod(b))
            values.append(cache[b])
    # The last rank of each tie counts every sample at or above the atom.
    values.sort(reverse=True)
    C = max(i*s for i, s in enumerate(values, 1)) / len(values)
    check(len(values) == jordan(q, n) and C == profile(Counter(values))[0], n, q)
    if (n, q) == (2, 2):
        check(values == [Fraction(9, 2), 4, 4] and C == 4, "strict tail")
    if "--table" in argv:
        print("n q C", n, q, C)
    return len(values)


def candidates(q):
    ds = [d for d in range(3, q+1) if q % d == 0]
    G = {d: Fraction(sum(gcd(q, t) >= d for t in range(q)), q) for d in ds}
    for d in ds:
        check(q*G[d] == sum(jordan(q//k, 1) for k in ds if k >= d), q, d)
    ps = [p for p in ds if jordan(p, 1) == p-1]
    P = {p: sum(Fraction(1, l) for l in ps if p <= l < p*p) for p in ps}
    for j in range(5, q*q+1):  # j = ceil(x^2), checking even the wider x > 2
        active = [p for p in ps if p < j <= p*p]
        if active:
            check(sum(Fraction(1, p) for p in active) <= P[min(active)], q, j)
        if q == 33 and j in (9, 10, 11, 12):
            check(active == {9: [3], 10: [], 11: [], 12: [11]}[j], q, j)
    if "--table" in argv:
        print("q", q, "gcd, band (multiply each weight by log(key)^r)", G, P)
    return len(G), len(P)


if __name__ == "__main__":
    for n, end in [(2, 36), (3, 24), (4, 12)]:
        print("n, last q, samples:", n, end, sum(strict(n, q) for q in range(2, end+1)))
    gcds, bands = zip(*(candidates(q) for q in range(2, 37)))
    print("gcd candidates, prime candidates:", sum(gcds), sum(bands))
