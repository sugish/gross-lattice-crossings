"""Finite regression for the signed primitive grids of poisson-fiber-inputs.md §2.

Run from the repository root with
    python -B -O paper/directional/pairs/check_signed_crt.py

This enumerates the input tuples and forms both signed sums directly. It
checks the conclusions of SignFiberSignedCRT, SignFiberHorizontalCRT,
SignFiberDoubleRow and SignFiberDoubleArc without using the Lean proofs.
These finite examples do not prove the general laws.
"""

from collections import Counter
from itertools import product
from math import gcd, prod

FAMILIES = (
    (), (3,), (4,), (6,), (3, 4), (5, 6), (5, 9),
    (3, 4, 5), (3, 5, 8), (7, 9, 10),
)
EXPECTED = dict(families=10, signs=43, tuples=2092505, rows=6855, free=79, radii=6932)


def check_free(q, xs, label, counts):
    """Check the complete histogram and the spacing and probability bounds."""
    counts["free"] += 1
    n = q // gcd(q, 2)
    # The order-n numerator of the doubled point is obtained from 2a mod q.
    hist = Counter((2 * a % q) * n // q for a in xs)
    units = {a for a in range(n) if gcd(a, n) == 1}
    if hist.keys() != units or len(set(hist.values())) != 1:
        raise ValueError(("nonuniform doubled units", label, hist))
    if n == 1:  # Only the empty family. The near-zero result excludes it.
        return

    # All jumps of the closed-arc count occur at even t for v = t/(2n).
    # The odd t also test the intervals between jumps.
    for t in range(n + 1):
        counts["radii"] += 1
        hits = sum(k for a, k in hist.items() if 2 * min(a, n - a) <= t)
        if t < 2 and hits:
            raise ValueError(("below spacing", label, t))
        # Square hits/|xs| <= (2 + sqrt(30)) sqrt(t/(2n)) once.
        # Move the 34 term to the left and square only if it is positive.
        z = t * len(xs) ** 2
        excess = 2 * n * hits ** 2 - 34 * z
        if excess > 0 and excess ** 2 > 480 * z ** 2:
            raise ValueError(("closed arc", label, t, hits, len(xs)))


def check_family(orders, counts):
    q = prod(orders)
    target = bytearray(
        gcd(a, b, q) == 1 for b in range(q) for a in range(q)
    )
    counts["families"] += 1
    for signs in product((-1, 1), repeat=len(orders)):
        counts["signs"] += 1
        weights = tuple(s * (q // m) for s, m in zip(signs, orders))
        seen = bytearray(q * q)
        for bs in product(*(range(m) for m in orders)):
            counts["rows"] += 1
            label = (orders, signs, bs)
            b = sum(w * y for w, y in zip(weights, bs)) % q
            # Enumerate primitive inputs directly, before testing the predicted
            # coprimality condition on the output.
            local = [
                [a for a in range(m) if gcd(a, y, m) == 1]
                for y, m in zip(bs, orders)
            ]
            xs = set()
            for aa in product(*local):
                a = sum(w * x for w, x in zip(weights, aa)) % q
                key = b * q + a
                if seen[key] or not target[key]:
                    raise ValueError(("collision or imprimitive output", label, aa, a, b))
                seen[key] = 1
                xs.add(a)
            counts["tuples"] += len(xs)
            d = prod(gcd(y, m) for y, m in zip(bs, orders))
            if xs != {a for a in range(q) if gcd(a, d) == 1}:
                raise ValueError(("conditional horizontal support", label, d))
            if all(2 * y % m == 0 for y, m in zip(bs, orders)):
                check_free(q, xs, label, counts)
        if seen != target:
            raise ValueError(("missing primitive pair", orders, signs))


def check_row_weights():
    """The exact event J={6,7}. Distinct rows have unequal multiplicity."""
    from fractions import Fraction

    def block(n, free):
        return [(a, b) for a in range(n) for b in range(n)
                if gcd(a, b, n) == 1 and (2*b % n == 0) == free]

    rows = Counter()
    sums = Counter()
    for (_, y), (_, b), (_, d) in product(block(5, False), block(6, True), block(7, True)):
        # h=1/6, z=1. At the only passing ordinate |v|=1/10, the
        # normalized horizontal section covers the entire circle.
        u = (42*y + 35*b + 30*d) % 210
        v = min(u, 210-u)
        if v <= 35 and 4*(35**2-v**2) < 35**2:
            raise ArithmeticError("partial horizontal section")
        rows[b] += 1
        sums[b] += 4*3 if v <= 35 else 0
    direct = Fraction(sum(sums.values()), 4**2 * sum(rows.values()))
    means = {b: Fraction(sums[b], 4**2 * n) for b, n in rows.items()}
    weighted = sum(rows[b]*means[b] for b in rows) / sum(rows.values())
    equal = sum(means.values()) / len(means)
    if (dict(rows), direct, weighted, equal) != (
            {0: 240, 3: 480}, Fraction(1, 4), Fraction(1, 4), Fraction(3, 16)):
        raise ArithmeticError((rows, direct, weighted, equal))
    print("exact pattern OK", dict(rows), "weighted", weighted, "equal rows", equal)


def main():
    check_row_weights()
    counts = Counter()
    for orders in FAMILIES:
        check_family(orders, counts)
    if counts != EXPECTED:
        raise ValueError(("unexpected coverage", counts, EXPECTED))
    print("signed CRT OK", *(f"{key}={counts[key]}" for key in EXPECTED))


if __name__ == "__main__":
    main()
