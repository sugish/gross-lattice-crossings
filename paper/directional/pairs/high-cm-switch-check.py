"""Finite checks for high-cm-switch.md. Python 3.9+, standard library.

The two small labels illustrate the signed incidence identity only.
They do not instantiate the asymptotic prime-supply hypotheses.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def exp_enclosure(x):
    # Taylor through order 40, followed by a geometric upper bound.
    term = total = Q(1)
    for i in range(1, 41):
        term *= x / i
        total += term
    return total, total + term * (x / 41) / (1 - x / 42)


def capacity_checks():
    d, lo, hi = map(Q, (".012", ".377", ".497"))
    c2, c3 = Q(".60"), Q(".38")
    ell0, ell1 = Q("3.4"), Q("3.69")
    require(exp_enclosure(ell0)[1] < (lo - d) / d, "left logarithm")
    require(exp_enclosure(ell1)[1] < (hi - d) / d, "right logarithm")
    require(lo / (lo - d) < Q("1.04"), "logarithm derivative")
    zeta2_bound = sum(Q(1, i * i) for i in range(1, 17)) + Q(1, 16)
    require(zeta2_bound < Q("1.65"), "discarded corner")
    require(ell0 > Q("1.04"), "g2 decreasing")
    require(ell0**2 - Q("1.65") > Q("2.08") * ell0,
            "g3 lower bound decreasing")
    require(c2 * ell1 / hi > Q("4.4"), "g2 capacity")
    require(c3 * (ell1**2 - Q("1.65")) / (2 * hi) > Q("4.4"),
            "g3 capacity")
    matched = (hi - lo) * Q("4.4")
    require(matched > Q(1, 2), "matched capacity")
    require(exp_enclosure(Q("2.4"))[0] > (hi - lo + d) / d,
            "small-product logarithm")
    require(exp_enclosure(Q("2.31"))[0] > (hi - lo) / d,
            "large-product logarithm")
    used = max(c3 * Q("2.4"), (1 - lo) * (c2 + c3 * Q("2.31")))
    require(used < 1, "negative increments")
    print(f"Capacity per order >= {matched}, debit fraction < {used}")


def is_prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


def incidence_checks():
    labels = ((19, 173), (11, 13, 23))
    scale, start, end = 100_000_000, 150_000_000, 150_600_000
    delta = Counter()
    for factors in labels:
        require(len(set(factors)) == len(factors), "repeated factor")
        require(all(is_prime(p) for p in factors), "composite label factor")
        for j in range(len(factors) + 1):
            for subset in combinations(factors, j):
                s = prod(subset)
                t = next(t for t in range(start // s + 1, end // s + 1)
                         if s * t % 4 == 3 and is_prime(t))
                require(t * t > 2 * scale, "completing prime too small")
                delta[s * t] += (-1)**(j + 1)
    require(sum(delta.values()) == 0, "total change")
    require(sum(v for n, v in delta.items() if is_prime(n)) == -2,
            "prime change")
    discrepancies = {}
    for e in range(1, isqrt(2 * scale) + 1):
        total = sum(v for n, v in delta.items() if n % e == 0)
        if total:
            discrepancies[e] = total
    require(discrepancies == {3287: -1, 3289: 1}, "divisor signature")
    print(f"Prime change -2, total change 0, divisor signature {discrepancies}")


if __name__ == "__main__":
    capacity_checks()
    incidence_checks()
