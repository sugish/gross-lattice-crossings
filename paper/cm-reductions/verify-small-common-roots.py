"""Verify the first three- and four-label obstructions with a common rational root.

Requires python-flint 0.9.0. Use --exhaustive to search every prime from 5.
"""
import argparse
from collections import defaultdict
from functools import cache, reduce
from itertools import combinations
from math import isqrt
from operator import and_

from flint import fmpz_poly, nmod_poly


EXAMPLES = ((137, 22, (47, 111, 131)), (5101, 2899, (2591, 2663, 4931, 5071)))


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def fundamental(d):
    if d % 4 == 3:
        part = d
    elif d % 16 in (4, 8):
        part = d // 4
    else:
        return False
    return all(part % (q * q) for q in range(2, isqrt(part) + 1))


@cache
def class_coefficients(d):
    return tuple(map(int, fmpz_poly.hilbert_class_poly(-d).coeffs()))


def class_polynomial(p, d):
    return nmod_poly([c % p for c in class_coefficients(d)], p)


def check_example(p, root, labels):
    if not is_prime(p) or not all(
        3 <= d < p and fundamental(d) and pow(-d, (p - 1) // 2, p) == p - 1
        for d in labels
    ):
        raise ValueError("inadmissible input")
    polys = [class_polynomial(p, d) for d in labels]
    linear = nmod_poly([-root % p, 1], p)
    if reduce(lambda f, g: f.gcd(g), polys) != linear:
        raise ValueError("full gcd")
    for i, d in enumerate(labels):
        common = reduce(lambda f, g: f.gcd(g), polys[:i] + polys[i + 1:])
        quotient, remainder = divmod(common, linear)
        factors = quotient.factor()[1]
        if remainder or quotient.degree() != 2 or factors != [(quotient, 1)]:
            raise ValueError(("omission", d))
        print(f"p={p}, omit {d}: (x-{root}) times ({quotient})")


def has_family(p, size):
    quadratics = {}
    by_linear_root = defaultdict(list)
    for d in range(3, p):
        if not fundamental(d) or pow(-d, (p - 1) // 2, p) != p - 1:
            continue
        poly = class_polynomial(p, d)
        roots = [int(root) for root, _ in poly.roots()]
        if not roots:
            continue
        mask = 0
        for factor, _ in poly.factor()[1]:
            if factor.degree() == 2:
                key = tuple(map(int, factor.coeffs()))
                mask |= 1 << quadratics.setdefault(key, len(quadratics))
        if mask.bit_count() >= size - 1:
            for root in roots:
                by_linear_root[root].append(mask)
    for masks in by_linear_root.values():
        for family in combinations(masks, size):
            if reduce(and_, family):
                continue
            if all(reduce(and_, family[:i] + family[i + 1:]) for i in range(size)):
                return True
    return False


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    for p, root, labels in EXAMPLES:
        check_example(p, root, labels)
        if args.exhaustive:
            size = len(labels)
            first = next((q for q in range(5, p + 1) if is_prime(q) and has_family(q, size)), None)
            if first != p:
                raise ValueError(("minimum", size, first))
            print(f"First characteristic for size {size}: {p}", flush=True)
